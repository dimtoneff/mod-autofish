#include "CharacterPackets.h"
#include "Config.h"
#include "GameObject.h"
#include "Item.h"
#include "Log.h"
#include "LootMgr.h"
#include "ObjectAccessor.h"
#include "Opcodes.h"
#include "Player.h"
#include "ScriptMgr.h"
#include "SharedDefines.h"
#include "WorldPacket.h"
#include "WorldSession.h"

#include <algorithm>
#include <list>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

namespace
{
    bool sEnabled = true;
    bool sServerAutoLoot = true;
    bool sAutoRecast = true;
    uint32 sTickMs = 200;
    float sScanRange = 30.0f;
    uint32 sRecastDelayMs = 500;
    uint32 sRecastSpell = 18248;
    uint32 sAutoLootDelayMs = 120;
    uint32 sRequiredItemId = 0;
    uint32 sRequiredEquipId = 0;
    constexpr uint32 AFK_GUARD_GRACE_MS = 60000;
    bool sPreventAfk = true;
    std::vector<uint32> sBobberEntries;

    struct GuidHash
    {
        std::size_t operator()(ObjectGuid const &g) const noexcept { return std::hash<uint64>()(g.GetRawValue()); }
    };

    std::unordered_map<ObjectGuid, uint32, GuidHash> sRecastTimers;

    struct AfkGuard
    {
        uint32 graceMs = 0;
        bool clientAfk = false;
    };
    std::unordered_map<ObjectGuid, AfkGuard, GuidHash> sAfkGuards;

    struct PendingLoot
    {
        uint32 timer;
    };
    std::unordered_map<ObjectGuid, PendingLoot, GuidHash> sLootTimers;

    std::vector<uint32> ParseEntryList(std::string const &csv)
    {
        std::vector<uint32> out;
        std::stringstream ss(csv);
        std::string item;
        while (std::getline(ss, item, ','))
        {
            item.erase(0, item.find_first_not_of(" \t\r\n"));
            item.erase(item.find_last_not_of(" \t\r\n") + 1);
            if (!item.empty())
                out.push_back(uint32(std::stoul(item)));
        }
        return out;
    }

    bool HasEquippedItem(Player *plr, uint32 entry)
    {
        if (!entry)
            return true;
        for (uint8 slot = EQUIPMENT_SLOT_START; slot < EQUIPMENT_SLOT_END; ++slot)
        {
            if (Item *it = plr->GetItemByPos(INVENTORY_SLOT_BAG_0, slot))
                if (it->GetEntry() == entry)
                    return true;
        }
        return false;
    }

    bool RequirementMet(Player *plr)
    {
        if (!plr)
            return false;
        if (sRequiredItemId && !plr->HasItemCount(sRequiredItemId, 1, false))
            return false;
        if (sRequiredEquipId && !HasEquippedItem(plr, sRequiredEquipId))
            return false;
        return true;
    }

    void ScheduleRecast(Player *plr)
    {
        if (!sAutoRecast || !plr || !plr->IsInWorld())
            return;
        sRecastTimers[plr->GetGUID()] = sRecastDelayMs;
    }

    void ScheduleAutoLoot(Player *plr)
    {
        if (!sServerAutoLoot || !plr)
            return;
        sLootTimers[plr->GetGUID()] = PendingLoot{sAutoLootDelayMs};
    }

    void TickRecast(uint32 diff)
    {
        for (auto it = sRecastTimers.begin(); it != sRecastTimers.end();)
        {
            if (it->second > diff)
            {
                it->second -= diff;
                ++it;
            }
            else
            {
                Player *plr = ObjectAccessor::FindPlayer(it->first);
                if (plr && plr->IsInWorld() && plr->IsAlive() && !plr->IsInCombat() && RequirementMet(plr))
                    plr->CastSpell(plr, sRecastSpell, true);
                it = sRecastTimers.erase(it);
            }
        }
    }

    void TickAutoLoot(uint32 diff)
    {
        for (auto it = sLootTimers.begin(); it != sLootTimers.end();)
        {
            if (it->second.timer > diff)
            {
                it->second.timer -= diff;
                ++it;
                continue;
            }

            Player *plr = ObjectAccessor::FindPlayer(it->first);
            if (plr && plr->IsInWorld() && RequirementMet(plr))
            {
                ObjectGuid lootGuid = plr->GetLootGUID();
                if (lootGuid.IsGameObject())
                {
                    if (GameObject *lootGo = ObjectAccessor::GetGameObject(*plr, lootGuid))
                    {
                        Loot *loot = &lootGo->loot;

                        for (uint8 slot = 0; slot < loot->items.size(); ++slot)
                        {
                            LootItem &li = loot->items[slot];
                            if (li.is_looted)
                                continue;

                            InventoryResult msg = EQUIP_ERR_OK;
                            plr->StoreLootItem(slot, loot, msg);
                        }

                        const QuestItemMap &questItems = loot->GetPlayerQuestItems();
                        if (!questItems.empty())
                        {
                            uint8 baseSlot = static_cast<uint8>(loot->items.size());
                            for (uint8 i = 0; i < questItems.size(); ++i)
                            {
                                uint8 slot = baseSlot + i;
                                InventoryResult msg = EQUIP_ERR_OK;
                                plr->StoreLootItem(slot, loot, msg);
                            }
                        }

                        const QuestItemMap &ffaItems = loot->GetPlayerFFAItems();
                        if (!ffaItems.empty())
                        {
                            for (uint8 i = 0; i < ffaItems.size(); ++i)
                            {
                                uint8 slot = i;
                                InventoryResult msg = EQUIP_ERR_OK;
                                plr->StoreLootItem(slot, loot, msg);
                            }
                        }

                        if (loot->gold > 0)
                        {
                            plr->ModifyMoney(loot->gold);
                            loot->gold = 0;
                        }

                        plr->SendLootRelease(lootGuid);

                        if (lootGo->GetGoType() == GAMEOBJECT_TYPE_FISHINGNODE)
                            lootGo->SetLootState(GO_JUST_DEACTIVATED);
                    }
                }
            }

            it = sLootTimers.erase(it);
        }
    }

    GameObject* FindOwnBobber(Player* plr)
    {
        std::list<GameObject*> nearList;
        for (uint32 entry : sBobberEntries)
            plr->GetGameObjectListWithEntryInGrid(nearList, entry, sScanRange);

        GameObject* fallback = nullptr;
        for (GameObject* go : nearList)
        {
            if (!go || go->GetGoType() != GAMEOBJECT_TYPE_FISHINGNODE || go->GetOwnerGUID() != plr->GetGUID())
                continue;

            if (go->getLootState() == GO_READY)
                return go;

            if (!fallback)
                fallback = go;
        }

        return fallback;
    }

    void RefreshAfkGuard(Player* plr)
    {
        if (!sPreventAfk)
            return;

        AfkGuard& guard = sAfkGuards[plr->GetGUID()];
        guard.graceMs = std::max<uint32>(AFK_GUARD_GRACE_MS, sTickMs * 4);
        if (plr->isAFK())
        {
            guard.clientAfk = true;
            plr->ToggleAFK();
        }
    }

    bool SwallowAfkToggle(Player* plr, WorldPacket const& packet)
    {
        auto itr = sAfkGuards.find(plr->GetGUID());
        if (itr == sAfkGuards.end())
            return false;

        if (packet.size() < 8 || packet.read<uint32>(0) != CHAT_MSG_AFK)
            return false;

        uint32 const lang = packet.read<uint32>(4);

        std::string msg;
        if (packet.size() > 8)
        {
            WorldPacket copy(packet);
            copy.rpos(8);
            msg = copy.ReadCString(lang != LANG_ADDON);
        }

        AfkGuard& guard = itr->second;
        if (!msg.empty())
            guard.clientAfk = true;                 // "/afk <text>": client stays away, no toggle
        else
            guard.clientAfk = plr->isAFK() ? false : !guard.clientAfk;

        return true;
    }

    bool IsAfkLogoutRequest(Player* plr)
    {
        auto itr = sAfkGuards.find(plr->GetGUID());
        if (itr == sAfkGuards.end())
            return false;

        AfkGuard const& guard = itr->second;
        return guard.clientAfk || plr->isAFK();
    }

    void TickAfkGuards(uint32 diff)
    {
        for (auto itr = sAfkGuards.begin(); itr != sAfkGuards.end();)
        {
            AfkGuard& guard = itr->second;
            if (guard.graceMs > diff)
                guard.graceMs -= diff;
            else
                guard.graceMs = 0;

            if (!guard.graceMs)
            {
                itr = sAfkGuards.erase(itr);
                continue;
            }

            ++itr;
        }
    }

    void CatchFish(Player* plr, GameObject* bobber)
    {
        bobber->Use(plr);
        if (sServerAutoLoot)
            ScheduleAutoLoot(plr);

        ScheduleRecast(plr);
    }
}

class AutoFish_WorldScript : public WorldScript
{
public:
    AutoFish_WorldScript() : WorldScript("AutoFish_WorldScript") {}

    void OnAfterConfigLoad(bool) override
    {
        sEnabled = sConfigMgr->GetOption<bool>("AutoFish.Enabled", true);
        sPreventAfk = sConfigMgr->GetOption<bool>("AutoFish.PreventAFK", true);
        sServerAutoLoot = sConfigMgr->GetOption<bool>("AutoFish.ServerAutoLoot", true);
        sAutoRecast = sConfigMgr->GetOption<bool>("AutoFish.AutoRecast", true);
        sTickMs = sConfigMgr->GetOption<uint32>("AutoFish.TickMs", 200u);
        sScanRange = sConfigMgr->GetOption<float>("AutoFish.ScanRange", 30.0f);
        sRecastDelayMs = sConfigMgr->GetOption<uint32>("AutoFish.RecastDelayMs", 500u);
        sRecastSpell = sConfigMgr->GetOption<uint32>("AutoFish.RecastSpell", 18248u);
        sAutoLootDelayMs = sConfigMgr->GetOption<uint32>("AutoFish.AutoLootDelayMs", 120u);
        sRequiredItemId = sConfigMgr->GetOption<uint32>("AutoFish.RequiredItemId", 0u);
        sRequiredEquipId = sConfigMgr->GetOption<uint32>("AutoFish.RequiredEquipId", 0u);
        sBobberEntries = ParseEntryList(sConfigMgr->GetOption<std::string>("AutoFish.BobberEntries", "35591"));
    }

    void OnUpdate(uint32 diff) override
    {
        TickAfkGuards(diff);

        if (!sEnabled)
            return;

        static uint32 acc = 0;
        acc += diff;
        if (acc >= sTickMs)
        {
            acc = 0;
            auto const& players = ObjectAccessor::GetPlayers();
            for (auto const& kv : players)
            {
                Player* plr = kv.second;
                if (!plr || !plr->IsInWorld() || plr->IsGameMaster())
                    continue;

                if (!RequirementMet(plr))
                    continue;

                GameObject* bobber = FindOwnBobber(plr);
                if (!bobber)
                    continue;

                RefreshAfkGuard(plr);
                if (bobber->getLootState() == GO_READY)
                    CatchFish(plr, bobber);
            }
        }

        TickAutoLoot(diff);
        TickRecast(diff);
    }
};

class AutoFish_ServerScript : public ServerScript
{
public:
    AutoFish_ServerScript() : ServerScript("AutoFish_ServerScript", { SERVERHOOK_CAN_PACKET_RECEIVE }) {}

    [[nodiscard]] bool CanPacketReceive(WorldSession* session, WorldPacket const& packet) override
    {
        if (!sPreventAfk || !session)
            return true;

        Player* plr = session->GetPlayer();
        if (!plr || !plr->IsInWorld())
            return true;

        uint16 const opcode = packet.GetOpcode();
        if (opcode == CMSG_MESSAGECHAT)
        {
            // Swallowing the chat packet keeps the client from setting the server-side AFK flag while autofishing.
            return !SwallowAfkToggle(plr, packet);
        }
        else if (opcode == CMSG_LOGOUT_REQUEST)
        {
            if (!IsAfkLogoutRequest(plr))
                return true;

            session->SetLogoutStartTime(0);
            WorldPackets::Character::LogoutResponse response;
            response.LogoutResult = 2;
            response.Instant = false;
            session->SendPacket(response.Write());
            LOG_DEBUG("module.autofish", "Refused idle logout for {} while autofishing", plr->GetName());
            return false;
        }

        return true;
    }
};

class AutoFish_PlayerScript : public PlayerScript
{
public:
    AutoFish_PlayerScript() : PlayerScript("AutoFish_PlayerScript", { PLAYERHOOK_ON_LOGOUT }) {}

    void OnPlayerLogout(Player* player) override
    {
        sAfkGuards.erase(player->GetGUID());
    }
};

void AddSC_autofish_world()
{
    new AutoFish_WorldScript();
    new AutoFish_ServerScript();
    new AutoFish_PlayerScript();
}
