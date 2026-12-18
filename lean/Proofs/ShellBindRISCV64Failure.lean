import Proofs.ShellBindRISCV64Memory
namespace Libp2p.ShellBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doFailure (b : Boundary p s base state stop) (live : Live p s base t 100)
    {err : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in19 : t.regs.get? .x19 = some (state.result))
    (in21 : t.regs.get? .x21 = some (err))
    : ∃ u, Prefix p base stop state t ([event base 100 (some (state.result,8))]) u ∧
      Live p s base u 101 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.mem = (store p t state.result (err)).mem := by
  let m100 := t
  have l100 : Live p s base m100 100 := live
  have r100_19 : m100.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m100,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in21]
  have r100_21 : m100.regs.get? .x21 = some (err) := by
    simp (disch := decide) only [m100,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in21]
  have slot100 : Slot state state.result := (by simpa [word] using resultSlot b 0 (by decide) (by decide))
  have h100 := store_prefix b slot100 100 l100 (word := err) (ptr := state.result)
    (.Regidx 21) (.Regidx 19) 0 rfl (BitVec.add_zero _)
    (fun u regs => reg19 u _ (prep_read r100_19 regs (by decide)))
    (fun u regs => reg21 u _ (prep_read r100_21 regs (by decide)))
  rw [observe100 _ _ _ r100_19] at h100
  let m101 := stored 100 base (p.physical state.result) (err) m100
  have l101 : Live p s base m101 101 := l100.stored_next b slot100 _ rfl
  have mem100 := stored_memory (p:=p) (t:=m100) 100 base state.result (err) (show m100.mem = t.mem from rfl)
  change Prefix p base stop state m100 [event base 100 (some (state.result,8))] m101 at h100
  have r101_2 : m101.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m101,m100,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in21]
  exact ⟨m101,h100,l101,r101_2,mem100⟩

end Libp2p.ShellBind.RISCV64
