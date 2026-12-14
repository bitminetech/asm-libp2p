import Proofs.IdxAddRISCV64Check

namespace Libp2p.IdxAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
open Libp2p.ShellRoom.RISCV64 (borrow)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

theorem forward {p : Placement} {s t : Machine} {base state query output stop : Address}
    {q : Request} {cells : Cells} (b : Boundary p s base state query output stop q.slots)
    (inputs : Inputs p s state query q cells)
    {i : Nat} (live : Live p s base t 20) (inv : Invariant t state q i) (bound : i < q.slots) :
    ∃ u, Prefix p base stop state query output q.slots t (nextTrace base q.slots i) u ∧
      Live p s base u 16 ∧ Invariant u state q (advance q.slots i) := by
  let a := writeAdvanced base 20 t .x14 (BitVec.ofNat 64 i + 1#64)
  have aLive : Live p s base a 21 := live.written .x14 _ rfl rfl
  have aSlots : a.regs.get? .x11 = some (BitVec.ofNat 64 q.slots) := by
    unfold a
    rw [ read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact inv.slots
  have aIndex : a.regs.get? .x14 = some (BitVec.ofNat 64 i + 1#64) := read_written_same _ _ _ _ _ (by decide)
  have inc := op20 b live inv.cursor
  have branch := op21 b aLive aIndex aSlots
  have test : (BitVec.ofNat 64 i + 1#64).toNat < (BitVec.ofNat 64 q.slots).toNat ↔ i+1 < q.slots := by
    have h := inputs.valid.slotsFit
    rw [← show BitVec.ofNat 64 (i+1) = BitVec.ofNat 64 i + 1#64 from BitVec.ofNat_add _ _,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  by_cases h : i+1 < q.slots
  · rw [if_pos (test.mpr h)] at branch
    rw [nextTrace, if_pos h, advance, if_pos h]
    refine ⟨_, inc.append branch, ⟨stable_jump aLive.stable, aLive.same, pc_jumped _ _ _ _⟩, ?_⟩
    constructor <;> rw [reg_jumped _ _ _ _ _ (by decide) (by decide)] <;>
      simp (disch := decide) only [a, writeAdvanced, finishAt, prepared, read_put, read_put_other,
        inv.index, inv.slots, inv.value, BitVec.ofNat_add]
  · rw [if_neg (mt test.mp h)] at branch
    rw [nextTrace, if_neg h, advance, if_neg h]
    let m := fallthrough base 21 a
    have ml : Live p s base m 22 := by
      refine ⟨stable_fallthrough aLive.stable, aLive.same, ?_⟩
      rw [show m = fallthrough base 21 a from rfl, pc_fallen]
      change some (base + 56#64 + 4#64) = some (base + 60#64)
      rw [BitVec.add_assoc]
      rfl
    let c := writeAdvanced base 22 m .x14 0#64
    have cl : Live p s base c 23 := ml.written .x14 _ rfl rfl
    have reset := constant_prefix b ml.stable (ml.image b.image) 22 ml.pc
      (.Regidx 14) .x14 (by decide) rfl 0 rfl put14
    rw [observe_quiet _ _ _ (by decide)] at reset
    have jump := op23 b cl
    refine ⟨_, inc.append (branch.append (reset.append jump)), ⟨stable_jump cl.stable, cl.same, pc_jumped _ _ _ _⟩, ?_⟩
    constructor <;> rw [reg_jumped _ _ _ _ _ (by decide) (by decide)] <;>
      simp (disch := decide) only [c,m,a, writeAdvanced, finishAt, fallthrough, prepared, read_put, read_put_other,
        inv.index, inv.slots, inv.value]

theorem scan {p : Placement} {s t : Machine} {base state query output stop : Address}
    {q : Request} {cells : Cells} (b : Boundary p s base state query output stop q.slots)
    (inputs : Inputs p s state query q cells)
    {i found : Nat} {path : List Nat} (live : Live p s base t 16)
    (inv : Invariant t state q i) (search : Search q.slots cells i path found) :
    ∃ u, Prefix p base stop state query output q.slots t (probeTrace base state q.slots path) u ∧
      Live p s base u 24 ∧ u.regs.get? .x16 = some (slot state found) ∧
      u.regs.get? .x12 = some (q.value.setWidth 64) := by
  induction search generalizing t with
  | @vacant i bound empty =>
    obtain ⟨u, path, atEnd, same, ptr⟩ := check b inputs live inv bound
    rw [if_pos empty] at atEnd
    rw [probeTrace, if_pos rfl, List.append_nil]
    exact ⟨u, path, atEnd, ptr, same.value⟩
  | @occupied i rest found bound busy tail ih =>
    have ne : rest ≠ [] := by cases tail <;> simp
    obtain ⟨u, path, atNext, same, _⟩ := check b inputs live inv bound
    rw [if_neg busy] at atNext
    obtain ⟨v, step, next, after⟩ := forward b inputs atNext same bound
    obtain ⟨w, trailing, final, ptr, value⟩ := ih next after
    rw [probeTrace, if_neg ne]
    exact ⟨w, path.append (step.append trailing), final, ptr, value⟩

end Libp2p.IdxAdd.RISCV64
