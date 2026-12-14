import Proofs.OnAppScoreRISCV64Resume
import Proofs.VarintGetRISCV64Steps

noncomputable section
namespace Libp2p.OnAppScore.RISCV64
set_option maxRecDepth 14000
set_option maxHeartbeats 6200000
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open MplexHeader.RISCV64 (Outside physicalApart)
open VarintLength.RISCV64 (address_offset region_contains_offset applyPeerWrites applyPeerWrites_regs)
variable [placement : Placement] [peerPlacement : Peer.RISCV64.Placement]

open ConnHandle.RISCV64 (read_x2 read_x5 write_x5)

def branchState (base : Address) (i : Fin 17) (s : Machine) (taken : Bool) : Machine :=
  let u := prepare base i s
  let dst := if taken then sitePC base 13 else sequential base i
  put (if taken then put u .nextPC dst else u) .PC dst

theorem Active.branch {c : Call} {p : Mapping} {s t : Machine} {i j : Fin 17}
    (b : Boundary c p s) (a : Active c p s t i) (left right : regidx) (disp : BitVec 13)
    (x y : Address) (taken : Bool) (decision : taken = decide (x = y))
    (instr : (siteAt i).scalar = .BTYPE (disp, right, left, .BEQ))
    (lhs : ∀ m, m.regs = (prepare c.base i t).regs → (rX_bits left).run m = .ok x m)
    (rhs : ∀ m, m.regs = (prepare c.base i t).regs → (rX_bits right).run m = .ok y m)
    (dest : sitePC c.base i + disp.signExtend 64 = sitePC c.base 13)
    (next : (if taken then sitePC c.base 13 else sequential c.base i) = sitePC c.base j)
    (obs : observed c.base i t = wrapperEvent c p s i) :
    ClosedStep c p s i t (branchState c.base i t taken) ∧ Active c p s (branchState c.base i t taken) j := by
  let target := if taken then sitePC c.base 13 else sequential c.base i
  have choose (u : Machine) :
      (if x = y then put u .nextPC (sitePC c.base 13) else u) =
      (if taken then put u .nextPC target else u) := by
    by_cases h : x = y <;> simp [target, decision, h]
  have state {u : Machine} (stable : Stable p s u) :
      Stable p s (if taken then put (prepare c.base i u) .nextPC target else prepare c.base i u) := by
    have pre := stable.put .nextPC (sequential c.base i) rfl
    cases taken <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      first | exact pre | exact pre.put .nextPC target rfl
  refine ⟨⟨obs, ?_⟩, ⟨(state a.stable).put .PC target rfl, a.loaded.memory ?_,
    (read_put _ _ _).trans (congrArg some next), ?_⟩⟩
  · intro writes safe
    obtain ⟨stable, _, ready⟩ := b.peerReady a.stable a.loaded i a.pc writes safe
    let u := prepare c.base i (VarintLength.RISCV64.applyPeerWrites t writes)
    have regs : u.regs = (prepare c.base i t).regs := by
      simp only [u, prepare_peers, applyPeerWrites_regs]
    have atSite : u.regs.get? .PC = some (sitePC c.base i) := by
      rw [regs, prepare_read (by decide)]
      exact a.pc
    have compressed := (b.profile _ (stable.put .nextPC (sequential c.base i) rfl)).1
    have ran := VarintGet.RISCV64.execute_beq u (sitePC c.base i) x y left right disp
      (sitePC c.base 13) atSite (lhs u regs) (rhs u regs) dest b.missTarget compressed
    rw [choose] at ran
    have resume : (if taken then put u .nextPC target else u).regs.get? .nextPC = some target := by
      cases taken <;> exact read_put _ _ _
    have edge := ready.retire (by rw [instr]; exact ran) target resume
    have commute : branchState c.base i (VarintLength.RISCV64.applyPeerWrites t writes) taken =
        VarintLength.RISCV64.applyPeerWrites (branchState c.base i t taken) writes := by
      cases taken <;> simp [branchState, prepare_peers, VarintLength.RISCV64.put_peers]
    rw [← commute]
    exact edge
  · cases taken <;> rfl
  · unfold branchState
    rw [read_put_other _ _ _ _ (by decide)]
    cases taken
    · exact (prepare_read (by decide)).trans a.stack
    · exact (read_put_other _ _ _ _ (by decide)).trans ((prepare_read (by decide)).trans a.stack)

omit peerPlacement in
theorem branch_other (base : Address) (i : Fin 17) (s : Machine) (taken : Bool)
    (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
    (branchState base i s taken).regs.get? r = s.regs.get? r := by
  unfold branchState
  rw [read_put_other _ _ _ _ pc]
  cases taken
  · exact prepare_read next
  · exact (read_put_other _ _ _ _ next).trans (prepare_read next)


theorem Resumed.dispatch {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (a : Resumed c p s t) (taken : Bool)
    (choice : taken = decide (c.score p s = 0#64)) :
    ∃ u, Prefix c p s [6,7] t u ∧ Active c p s u (if taken then 13 else 8) ∧
      u.regs.get? .x5 = some (c.score p s) ∧ u.mem = t.mem := by
  let mid := advanceRegister c.base 6 t .x5 (c.score p s)
  have slot : c.frameWord c.out := frame_word c 2
  obtain ⟨read,active⟩ := a.active.load (j := 7) b (r 2) (r 5) .x5 id 16 c.frame c.out
    (c.score p s) rfl (fun m regs => read_x2 m _ (by
      rw [regs,prepare_read (by decide)]; exact a.active.stack))
    (.inl slot) rfl (aligned_word b.stackAligned slot) a.output write_x5
    (by decide) (by decide) rfl (by simp only [observed,wrapperEvent,a.active.stack,Option.map_some]; rfl) rfl
  have reg : mid.regs.get? .x5 = some (c.score p s) := advance_known _ _ _ _ _ (by decide)
  have dest : sitePC c.base 7 + (18#13).signExtend 64 = sitePC c.base 13 := by
    change c.base + 16#64 + 18#64 = c.base + 34#64
    rw [BitVec.add_assoc]; rfl
  have next : (if taken then sitePC c.base 13 else sequential c.base 7) =
      sitePC c.base (if taken then 13 else 8) := by
    cases taken
    · exact pc_next c.base 7 8 rfl
    · rfl
  obtain ⟨br,after⟩ := active.branch b (r 5) (r 0) 18 (c.score p s) 0 taken choice rfl
    (fun m regs => read_x5 m _ (by rw [regs,prepare_read (by decide)]; exact reg))
    (fun _ _ => rfl) dest next rfl
  refine ⟨_, .cons read (.cons br (.nil _)), after, ?_, ?_⟩
  · exact (branch_other _ 7 mid taken .x5 (by decide) (by decide)).trans reg
  · cases taken <;> rfl

end Libp2p.OnAppScore.RISCV64
