import Proofs.PeerScoreRISCV64Ops
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

variable {p : Mapping} {s t : Machine} {c : Call} {status : Word} {ctl : BitVec 32}

theorem Control.rounding {f g : Option (BitVec 32)} {u v : Option Word}
    (h : Control f u g v) (init : ∃ a, f = some a ∧ _get_Fcsr_FRM a = 0) :
    ∃ a, g = some a ∧ _get_Fcsr_FRM a = 0 := by
  induction h with
  | same => exact init
  | dirty _ ih => exact ih
  | @sticky a _ _ ff ih =>
    obtain ⟨b,eq,hb⟩ := ih
    cases eq
    exact ⟨RISCV64.sticky a ff,rfl,(stickyMode a ff).trans hb⟩

theorem Stable.mark (h : Stable p s t) (ms : t.regs.get? .mstatus = some status) :
    Stable p s (dirty t status) := by
  refine ⟨?_,h.tags,h.effects,h.cycles,h.choices,h.ordinary,?_⟩
  · intro r keep fc m
    rw [dirty,read_put_other _ _ _ _ m,read_put_other _ _ _ _ m]
    exact h.registers r keep fc m
  · have prior := h.control
    rw [ms] at prior
    simp only [dirty,getOther _ .mstatus .fcsr _ (by decide),read_put]
    exact .dirty prior

theorem Stable.flags (h : Stable p s t) (sc : t.regs.get? .fcsr = some ctl)
    (ms : t.regs.get? .mstatus = some status) (ff : BitVec 5) :
    Stable p s (accrue t ctl status ff) := by
  have updated : Stable p s (RISCV64.put t .fcsr (sticky ctl ff)) := by
    refine ⟨?_,h.tags,h.effects,h.cycles,h.choices,h.ordinary,?_⟩
    · intro r keep fc m
      rw [getOther _ _ _ _ fc]
      exact h.registers r keep fc m
    · have prior := h.control
      rw [sc] at prior
      rw [getOther _ .fcsr .mstatus _ (by decide),read_put]
      exact .sticky prior ff
  unfold accrue
  split
  · exact updated.mark ((getOther _ .fcsr .mstatus _ (by decide)).trans ms)
  · exact updated

theorem Stable.commit (h : Stable p s t) (ms : t.regs.get? .mstatus = some status)
    (d : Destination) (v : Word) : Stable p s (dirty (d.putLow t v) status) := by
  apply Stable.mark
  · cases d <;> exact h.put _ _ rfl
  · cases d <;> unfold Destination.putLow <;> rw [getOther _ _ _ _ (by decide)] <;> exact ms

theorem Stable.result (h : Stable p s t) (sc : t.regs.get? .fcsr = some ctl)
    (ms : t.regs.get? .mstatus = some status) (d : Destination) (ans : BitVec 5 × Word) :
    Stable p s (writeResult d t ctl status ans) :=
  (h.flags sc ms ans.1).commit (accruedMstatus _ _ _ _ ms) _ _

theorem dirtyOther (t : Machine) (x : Word) {r : Register} (h : r ≠ .mstatus) :
    (dirty t x).regs.get? r = t.regs.get? r := by
  rw [dirty,getOther _ _ _ _ h,getOther _ _ _ _ h]

theorem accrueOther (t : Machine) (a : BitVec 32) (x : Word) (ff : BitVec 5)
    {r : Register} (m : r ≠ .mstatus) (fc : r ≠ .fcsr) :
    (accrue t a x ff).regs.get? r = t.regs.get? r := by
  unfold accrue
  split <;> simp only [dirtyOther _ _ m,getOther _ _ _ _ fc]

theorem putLowOther (d : Destination) (t : Machine) (x : Word) {r : Register}
    (h : r ∉ [Register.f0,.f1,.f10,.f11,.f12,.f17]) :
    (d.putLow t x).regs.get? r = t.regs.get? r := by
  cases d <;> unfold Destination.putLow <;> apply getOther <;> intro eq <;> subst r <;> exact h (by simp)

theorem resultOther (d : Destination) (t : Machine) (a : BitVec 32) (x : Word)
    (ans : BitVec 5 × Word) {r : Register}
    (h : r ∉ [Register.f0,.f1,.f10,.f11,.f12,.f17]) (m : r ≠ .mstatus) (fc : r ≠ .fcsr) :
    (writeResult d t a x ans).regs.get? r = t.regs.get? r := by
  rw [writeResult,dirtyOther _ _ m,putLowOther _ _ _ h,accrueOther _ _ _ _ m fc]

theorem resultMem (d : Destination) (t : Machine) (a : BitVec 32) (x : Word)
    (ans : BitVec 5 × Word) : (writeResult d t a x ans).mem = t.mem := by
  unfold writeResult accrue
  split <;> cases d <;> rfl

theorem resultCSR (e : Boundary c p s) (h : Stable p s t) :
    ∃ ctl status, t.regs.get? .fcsr = some ctl ∧ _get_Fcsr_FRM ctl = 0 ∧ t.regs.get? .mstatus = some status := by
  obtain ⟨ctl,sc,mode⟩ := h.control.rounding e.rounding
  obtain ⟨status,_,ms,_⟩ := e.dataProfile _ h
  exact ⟨ctl,status,sc,mode,ms⟩

end Libp2p.PeerScore.RISCV64
