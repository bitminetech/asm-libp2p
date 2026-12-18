import Proofs.ShellMoveRISCV64Equal
import Proofs.ShellFlushRISCV64Job
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

theorem compactEntry (b : Boundary p s base state stop) (linked : Linked p s base state)
    (l : Live p s base t 49) (same : Same (Temp p state) s t)
    (a : t.regs.get? .x10 = some (descriptor state))
    (x : t.regs.get? .x11 = some (descriptor state))
    (d : t.regs.get? .x12 = some (payload state))
    {n : Nat} (fit : n ≤ state.used)
    (job : Copy.RISCV64.readCopyJob p t (descriptor state) = fields state n) :
    Copy.RISCV64.Entry p (moveBase base) (descriptor state) (descriptor state)
      (payload state) (base+200) (inputs state) (invoked49 base t) := by
  have actual : Copy.RISCV64.readCopyJob p (invoked49 base t) (descriptor state) =
      fields state n := job
  have md := descriptorPos b
  obtain ⟨_,hi,align⟩ := payloadPos b linked
  have size : (word state.used).toNat = state.used :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by have := b.limit;omega))
  refine ⟨?_,?_,?_,?_,?_,?_,?_,by simp [inputs],md.1,md.2,?_,?_,?_,
    invoked49Link base t,evenOffset base 200 b.even (by decide),moveOutside base⟩
  · rw [actual]
    change Copy.RISCV64.Boundary _ _ _ _ ⟨_,(word state.used).toNat⟩
    rw [size]
    exact linked.moveAccess _ (invoked49Stable l.stable)
  · refine ⟨linked.moveCode.valid,?_,linked.moveCode.even⟩
    intro j hj
    exact (Same.code same.allOwned linked.moveFree j hj).trans (linked.moveCode.image j hj)
  · change (invoked49 base t).regs.get? .PC = some (moveBase base+0#64)
    rw [BitVec.add_zero,invoked49,read_put]
  · exact (invoked49Regs _ (by decide) (by decide) (by decide)).trans a
  · exact (invoked49Regs _ (by decide) (by decide) (by decide)).trans x
  · exact (invoked49Regs _ (by decide) (by decide) (by decide)).trans d
  · rw [actual,jobValue b fit]
    exact ⟨md.2,align,by change (descriptor state).toNat+0 < 2^64;omega,
      hi,.inr (.inr rfl)⟩
  · rw [actual]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [actual]
    change (⟨payload state,(word state.used).toNat⟩ : Region) ∈ inputs state
    rw [size]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rw [actual]
    change Copy.RISCV64.IsolatedWrites _ ⟨_,(word state.used).toNat⟩
    rw [size]
    exact linked.isolated

theorem extended (st : Stable p s t) (g : Copy.RISCV64.Stable p t u) :
    Stable p s u := by
  refine st.trans ⟨?_,g.1.tags,g.1.effects,g.1.cycles,g.1.choices,g.2⟩
  intro r ok
  apply g.1.registers
  cases r <;> first | rfl | contradiction

theorem compacted {n : Nat} (b : Boundary p s base state stop) (fit : n ≤ state.used)
    (entry : Copy.RISCV64.Entry p (moveBase base) (descriptor state) (descriptor state)
      (payload state) (base+200) (inputs state) t)
    (job : Copy.RISCV64.readCopyJob p t (descriptor state) = fields state n) :
    ∃ u, Copy.RISCV64.Serial (moveBase base) (descriptor state) (descriptor state)
        (payload state) (base+200) p t u ∧
      Copy.RISCV64.Frame p ⟨payload state,state.used⟩ t u ∧
      Copy.RISCV64.Status u 0 ∧
      Copy.RISCV64.memoryView p u = ShellMove.reference (Copy.RISCV64.memoryView p t)
        (payload state).toNat state.used n := by
  obtain ⟨v,first,path,fr,status,bytes⟩ := Copy.RISCV64.invoke_reference entry.boundary
    entry.code entry.pc entry.argument entry.source entry.destination entry.layout entry.descriptor
    entry.descriptorValid entry.descriptorAligned entry.sourceInput entry.stateInput entry.isolated
    entry.link entry.even entry.outside
  have size : (word state.used).toNat = state.used :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by have := b.limit;omega))
  rw [job] at fr
  change Copy.RISCV64.Frame p ⟨_,(word state.used).toNat⟩ _ _ at fr
  rw [size] at fr
  have spec := ShellMove.compact (Copy.RISCV64.memoryView p t)
    (descriptor state).toNat (payload state).toNat state.used n fit
  simp only [job,jobValue b fit,spec] at status bytes
  exact ⟨v,⟨first,path.trace⟩,fr,status,bytes⟩

end Libp2p.ShellFlush.RISCV64
