import Proofs.PromiseDropPeerRISCV64Iteration
import Proofs.PromiseDropPeerRISCV64Memory

noncomputable section
namespace Libp2p.PromiseDropPeer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites address_offset region_contains_offset)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {c : Call} {p : Mapping} {s t u v : Machine}


theorem scan (e : Entry c p s) {cursor : Address} {n : Nat}
    (loopAt : LoopAt c p s t cursor n) (rows : Rows c cursor n) (apart : RowsApart cursor n)
    (same : RowsSame c p t cursor n) (small : n < 2^64) :
    ∃ u, ClosedRun c p (scanTrace c cursor n) t u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.returnPC ∧ u.regs.get? .x10 = some status ∧
      u.mem = (sweep c p cursor n t).mem := by
  induction n generalizing cursor t with
  | zero => exact leave e loopAt
  | succ n ih =>
    have value := same 0 (Nat.zero_lt_succ _)
    rw [record_zero] at value
    obtain ⟨mid,step,nextAt,mem⟩ := iteration e loopAt rows.head value (by omega)
    have next : RowsSame c p mid (cursor + 56) n := by
      have view : p.view mid = p.view
          (if c.original cursor = c.key then patchWord t (p.physical cursor) vacant else t) := by
        simp only [Placement.view,mem]
      unfold RowsSame
      rw [view]
      exact same.tail e rows apart
    obtain ⟨u,rest,stable,pc,val,finalMem⟩ := ih nextAt rows.tail apart.tail next (by omega)
    exact ⟨u,step.append rest,stable,pc,val,finalMem.trans (sweep_mem c p (cursor + 56) n mem)⟩

theorem execution (e : Entry c p s) :
    ∃ u, ClosedRun c p (fullTrace c) s u ∧ Matches c p s u ∧ Restored c p s u := by
  obtain ⟨t,start,atTable,initial⟩ := enter e
  have same : RowsSame c p s c.table capacity := fun i hi => e.original _ (allRows c i hi)
  have sameT : RowsSame c p t c.table capacity := by
    have view : p.view t = p.view s := by simp only [Placement.view,initial]
    unfold RowsSame
    rw [view]
    exact same
  obtain ⟨u,run,st,pc,val,mem⟩ :=
    scan e atTable (allRows c) (capacitySeparation _) sameT (by decide)
  have finalMem := mem.trans (sweep_mem c p c.table capacity initial)
  refine ⟨u,start.append run,⟨val,finalMem,?_⟩,pc,(st.registers .x2 rfl).trans e.stackReg,
    (st.registers .x1 rfl).trans e.link,st⟩
  rintro a ⟨i,hi,rfl⟩
  have view : p.view u = p.view (sweep c p c.table capacity s) := by
    simp only [Placement.view,finalMem]
  rw [view]
  exact sweep_correct e (allRows c) (capacitySeparation _) same i hi

end Libp2p.PromiseDropPeer.RISCV64
