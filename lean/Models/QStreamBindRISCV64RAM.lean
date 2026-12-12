import Models.QStreamBindRISCV64
import Models.VarintLengthRISCV64

namespace Libp2p.QStreamBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Libp2p.VarintLength.RISCV64 (patchByte)

def patchU32 (s : Machine) (physical : Address) (value : BitVec 32) : Machine :=
  (List.range 4).foldl
    (fun m i => patchByte m (physical + BitVec.ofNat 64 i) ((value >>> (8 * i)).setWidth 8)) s

/-- Stable ordinary RAM, translation and permission grants for one output word. -/
structure OrdinaryU32Write (s : Machine) (address physical : BitVec 64) : Prop where
  trans : (translateAddr (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Ok (.Physaddr physical, .PBMT_PMA, ())) s
  permit : (mem_write_ea (.Physaddr physical) 4 (.Store .Data) .PBMT_PMA false false false).run s =
    .ok (.Ok ()) s
  data : ∀ word : BitVec 32,
    (mem_write_value (.Physaddr physical) 4 word (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok true) (patchU32 s physical word)
  unmasked : (transform_effective_address (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Virtaddr address) s
  mstatus : ∃ bits : BitVec 64, s.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  user : s.regs.get? .cur_privilege = some .User
  translationMode : ∃ mode, (LeanRV64D.Functions.translationMode .User).run s = .ok mode s

end Libp2p.QStreamBind.RISCV64
