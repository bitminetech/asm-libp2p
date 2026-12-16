import Proofs.ScoreDeliveryRISCV64Scalar
import Proofs.ScoreDeliveryRISCV64Child
import Models.ScoreDeliveryRISCV64Path
noncomputable section
namespace Libp2p.ScoreDelivery.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



variable {m : Machine} {a cap mask old x : Word} {f : Controls}

theorem reloadCounter (e : Boundary c p s) (aok : c.counter a)
    (h : StateAt c p s t 42 m f mask)
    (addr : loadWord p t (c.frame+32) = a) (bound : loadWord p t (c.frame+40) = cap)
    (val : loadWord p t a = x) :
    ∃ u, Segment c.base c.caller t (reload c a) u ∧ StateAt c p s u 48 m f mask ∧
      u.regs.get? .x10 = some a ∧ u.regs.get? .x13 = some cap ∧ u.regs.get? .x14 = some x ∧
      u.regs.get? .x15 = some 0xffe0000000000000 ∧ u.regs.get? .x16 = some (cap <<< (1 : Nat)) := by
  obtain ⟨l42,sp,mem,ctl,slots⟩ := h
  let m42 := t
  have ptr42 : m42.regs.get? .x2 = some (c.frame) := by
    exact sp
  have ok42 : c.readable (c.frame+32) 8 := (canRead (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have value42 : loadWord p m42 (c.frame+32) = a := by
    exact addr
  let m43 := advanceRegister c.base 42 m42 .x10 (a)
  obtain ⟨h42,l43⟩ := l42.load (j:=43) (word:=a) (ptr:=c.frame) (a:=c.frame+32) e
    (.Regidx 2) (.Regidx 10) 32 .x10 id rfl ok42 (alignRead e ok42) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr42)) value42 put10 rfl (by decide) rfl
  have r42 : Recorded c (event c.base 42 (some (c.frame+32,8))) m42 m43 := by
    apply h42.recorded
    change event c.base 42 ((m42.regs.get? .x2).map (fun x => (x + 32#64,8))) = _
    rw [ptr42]; rfl
  have ptr43 : m43.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m43,m42,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp]
  have ok43 : c.readable (c.frame+40) 8 := (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have value43 : loadWord p m43 (c.frame+40) = cap := by
    exact bound
  let m44 := advanceRegister c.base 43 m43 .x13 (cap)
  obtain ⟨h43,l44⟩ := l43.load (j:=44) (word:=cap) (ptr:=c.frame) (a:=c.frame+40) e
    (.Regidx 2) (.Regidx 13) 40 .x13 id rfl ok43 (alignRead e ok43) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr43)) value43 put13 rfl (by decide) rfl
  have r43 : Recorded c (event c.base 43 (some (c.frame+40,8))) m43 m44 := by
    apply h43.recorded
    change event c.base 43 ((m43.regs.get? .x2).map (fun x => (x + 40#64,8))) = _
    rw [ptr43]; rfl
  have ptr44 : m44.regs.get? .x10 = some (a) := by
    simp (disch := decide) only [m44,m43,m42,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp]
  have ok44 : c.readable (a) 8 := canRead (.inr aok)
  have value44 : loadWord p m44 (a) = x := by
    exact val
  let m45 := advanceRegister c.base 44 m44 .x14 (x)
  obtain ⟨h44,l45⟩ := l44.load (j:=45) (word:=x) (ptr:=a) (a:=a) e
    (.Regidx 10) (.Regidx 14) 0 .x14 id rfl ok44 (alignRead e ok44) (BitVec.add_zero _)
    (reg10 _ _ ((prepare_read (by decide)).trans ptr44)) value44 put14 rfl (by decide) rfl
  have r44 : Recorded c (event c.base 44 (some (a,8))) m44 m45 := by
    apply h44.recorded
    change event c.base 44 ((m44.regs.get? .x10).map (fun x => (x + 0#64,8))) = _
    rw [ptr44]; simp
  let m46 := advanceRegister c.base 45 m45 .x15 (-1#64)
  have ex45 := Observed.RISCV64.execute_addi (prepared c.base 45 m45)
    _ (.Regidx 0) (.Regidx 15) (-1#12) (0)
    rfl (put15 _ _)
  obtain ⟨h45,l46⟩ := l45.writeReg (j:=46) e .x15 (-1#64) rfl (by decide) rfl ex45
  have r45 : Recorded c (event c.base 45) m45 m46 := h45.recorded rfl
  have src46 : m46.regs.get? .x15 = some (-1#64) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp]
  let m47 := advanceRegister c.base 46 m46 .x15 (0xffe0000000000000#64)
  have ex46 := execute_slli (prepared c.base 46 m46)
    _ (.Regidx 15) (.Regidx 15) 53 _ (by decide)
    (reg15 _ _ ((prepare_read (by decide)).trans src46)) (put15 _ _)
  obtain ⟨h46,l47⟩ := l46.writeReg (j:=47) e .x15 (0xffe0000000000000#64) rfl (by decide) rfl ex46
  have r46 : Recorded c (event c.base 46) m46 m47 := h46.recorded rfl
  have src47 : m47.regs.get? .x13 = some (cap) := by
    simp (disch := decide) only [m47,m46,m45,m44,m43,m42,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp]
  let m48 := advanceRegister c.base 47 m47 .x16 ((cap) <<< (1 : Nat))
  have ex47 := execute_slli (prepared c.base 47 m47)
    _ (.Regidx 13) (.Regidx 16) 1 _ (by decide)
    (reg13 _ _ ((prepare_read (by decide)).trans src47)) (put16 _ _)
  obtain ⟨h47,l48⟩ := l47.writeReg (j:=48) e .x16 ((cap) <<< (1 : Nat)) rfl (by decide) rfl ex47
  have r47 : Recorded c (event c.base 47) m47 m48 := h47.recorded rfl
  refine ⟨m48,r42 (r43 (r44 (r45 (r46 (r47 (.done _)))))),⟨l48,?_,mem.same rfl,?_,slots.same rfl⟩,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [controls,m48,m47,m46,m45,m44,m43,m42,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp] <;> first | exact ctl | rfl

end Libp2p.ScoreDelivery.RISCV64
