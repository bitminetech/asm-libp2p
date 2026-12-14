import Proofs.QAckedRISCV64Memory

namespace Libp2p.QAcked.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Handle.RISCV64 (Machine)
open QStreamOf.RISCV64 (Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable [placement : Placement] {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 48}


def borrow (a b : Address) : Address := if a.toNat < b.toNat then 1#64 else 0#64

theorem arithmetic (e : Entry c p s saved) (h : Live c p s t 27) {a b : Address}
    (flight : GPR.x5.get t a) (count : GPR.x6.get t b) :
    ∃ u, Prefix c p t (([27,28,29,30] : List (Fin 48)).map (eventAt c)) u ∧
      Live c p s u 31 ∧ GPR.x5.get u (remainingWord a b) ∧ u.mem = t.mem ∧
      ∀ r : GPR, r.reg ≠ .x5 → r.reg ≠ .x7 → ∀ x, r.get t x → r.get u x := by
  let v := advance c.base 27 t .x7 (borrow a b)
  have a27 : ClosedStep c p 27 t v := by
    apply closed_register e h .x7 (borrow a b) _ (fun _ => rfl)
    intro ws _
    exact execute_sltu _ .x5 .x6 .x7
      (GPR.read (prepare_get (peer_get flight ws))) (GPR.read (prepare_get (peer_get count ws)))
  have h28 : Live c p s v 28 := live_advance h _ _ rfl
  have va : GPR.x5.get v a := advance_keeps (by decide) flight
  have vb : GPR.x6.get v b := advance_keeps (by decide) count
  let w := advance c.base 28 v .x5 (a-b)
  have a28 : ClosedStep c p 28 v w := by
    apply closed_register e h28 .x5 (a-b) _ (fun _ => rfl)
    intro ws _
    exact execute_sub _ .x5 .x6 .x5
      (GPR.read (prepare_get (peer_get va ws))) (GPR.read (prepare_get (peer_get vb ws)))
  have h29 : Live c p s w 29 := live_advance h28 _ _ rfl
  let mask := borrow a b - 1
  have carry : GPR.x7.get w (borrow a b) := advance_keeps (by decide) (advance_get _ _ _ _ _)
  have sum : borrow a b + (-1#12).signExtend 64 = mask := by unfold mask;rw [BitVec.sub_eq_add_neg];rfl
  let y := advance c.base 29 w .x7 mask
  have a29 : ClosedStep c p 29 w y := closed_addi e h29 .x7 .x7 (-1) rfl carry sum rfl
  have h30 : Live c p s y 30 := live_advance h29 _ _ rfl
  have diff : GPR.x5.get y (a-b) := advance_keeps (by decide) (advance_get _ _ _ _ _)
  have flags : GPR.x7.get y mask := advance_get _ _ _ _ _
  let u := advance c.base 30 y .x5 ((a-b) &&& mask)
  have a30 : ClosedStep c p 30 y u := by
    apply closed_register e h30 .x5 ((a-b) &&& mask) _ (fun _ => rfl)
    intro ws _
    exact execute_and _ .x5 .x7 .x5
      (GPR.read (prepare_get (peer_get diff ws))) (GPR.read (prepare_get (peer_get flags ws)))
  refine ⟨u,.next a27 (.next a28 (.next a29 (.next a30 (.nil _)))),live_advance h30 _ _ rfl,?_,rfl,?_⟩
  · rw [← subtract_masked]
    exact advance_get _ _ _ _ _
  · intro r d5 d7 x known
    exact advance_keeps d5 (advance_keeps d7 (advance_keeps d5 (advance_keeps d7 known)))

end Libp2p.QAcked.RISCV64
