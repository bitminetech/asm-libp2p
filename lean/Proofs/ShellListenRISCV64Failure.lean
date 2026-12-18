import Proofs.ShellListenRISCV64Memory
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doFailure (b : Boundary p s base state stop) (live : Live p s base t 94)
    {err : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in19 : t.regs.get? .x19 = some (state.result))
    (in21 : t.regs.get? .x21 = some (err))
    : ∃ u, Prefix p base stop state t ([event base 94 (some (state.result,8))]) u ∧
      Live p s base u 95 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.mem = (store p t state.result (err)).mem := by
  let m94 := t
  have l94 : Live p s base m94 94 := live
  have r94_19 : m94.regs.get? .x19 = some (state.result) := by
    simp (disch := decide) only [m94,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in21]
  have r94_21 : m94.regs.get? .x21 = some (err) := by
    simp (disch := decide) only [m94,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in21]
  have slot94 : Slot state state.result := (by simpa [word] using resultSlot b 0 (by decide) (by decide))
  have h94 := store_prefix b slot94 94 l94 (word := err) (ptr := state.result)
    (.Regidx 21) (.Regidx 19) 0 rfl (BitVec.add_zero _)
    (fun u regs => reg19 u _ (prep_read r94_19 regs (by decide)))
    (fun u regs => reg21 u _ (prep_read r94_21 regs (by decide)))
  rw [observe94 _ _ _ r94_19] at h94
  let m95 := stored 94 base (p.physical state.result) (err) m94
  have l95 : Live p s base m95 95 := l94.stored_next b slot94 _ rfl
  have mem94 := stored_memory (p:=p) (t:=m94) 94 base state.result (err) (show m94.mem = t.mem from rfl)
  change Prefix p base stop state m94 [event base 94 (some (state.result,8))] m95 at h94
  have r95_2 : m95.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m95,m94,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in19,in21]
  exact ⟨m95,h94,l95,r95_2,mem94⟩

end Libp2p.ShellListen.RISCV64
