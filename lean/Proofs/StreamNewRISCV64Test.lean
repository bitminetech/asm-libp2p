import Proofs.StreamNewRISCV64Lookup
noncomputable section
namespace Libp2p.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem testSlot (e : Boundary c p s) (l20 : Live c p s t 20)
    (mem : t.mem = (checked c p s).mem) (sp : t.regs.get? .x2 = some c.frame) :
    ∃ u, SegmentAt c t (test c) u ∧ Live c p s u (if slot c.q = 0#64 then 73 else 23) ∧
      u.mem = (checked c p s).mem ∧ u.regs.get? .x2 = some c.frame ∧
      u.regs.get? .x13 = some (slot c.q) := by
  let m20 := t
  have delta := (slotRest e).same mem
  have ptr20 : m20.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m20,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp]
  have ok20 : c.readable (c.frame+32) 8 := ⟨rfl,.inl (.inl (.inr (.inr (.inr (.inl rfl)))) : c.writable (c.frame+32))⟩
  have read20 : loadWord p m20 (c.frame+32) = c.actions := by
    exact keep32 e delta
  let m21 := advanceRegister c.base 20 m20 .x12 (c.actions)
  obtain ⟨h20,l21⟩ := l20.load (j:=21) (ptr:=c.frame) (a:=c.frame+32) (word:=c.actions) e
    (.Regidx 2) (.Regidx 12) 32 .x12 id rfl ok20 (alignRead e ok20) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr20))
    read20 put12 rfl (by decide) rfl
  have r20 : Recorded c (event c.base 20 (some (c.frame+32,8))) m20 m21 := by
    apply h20.recorded
    change event c.base 20 ((m20.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr20]; rfl
  have ptr21 : m21.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [m21,m20,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp]
  have ok21 : c.readable (c.actions) 8 := ⟨rfl,.inl (outputW c)⟩
  have read21 : loadWord p m21 (c.actions) = slot c.q := by
    rw [sameRead p (show m21.mem = (checked c p s).mem from mem)]; exact checkedValue e
  let m22 := advanceRegister c.base 21 m21 .x13 (slot c.q)
  obtain ⟨h21,l22⟩ := l21.load (j:=22) (ptr:=c.actions) (a:=c.actions) (word:=slot c.q) e
    (.Regidx 12) (.Regidx 13) 0 .x13 id rfl ok21 (alignRead e ok21) (BitVec.add_zero _)
    (reg12 _ _ ((prepare_read (by decide)).trans ptr21))
    read21 put13 rfl (by decide) rfl
  have r21 : Recorded c (event c.base 21 (some (c.actions,8))) m21 m22 := by
    apply h21.recorded
    change event c.base 21 ((m21.regs.get? .x12).map (fun y => (y + (0#64),8))) = _
    rw [ptr21]; simp
  have branchVal22 : m22.regs.get? .x13 = some (slot c.q) := by
    simp (disch := decide) only [m22,m21,m20,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp]
  let m23 := go c.base 22 73 m22 (slot c.q = 0#64)
  obtain ⟨h22,l23⟩ := l22.choose (j:=73) (k:=23) e rfl (slot c.q = 0#64)
    (branch22 e l22 branchVal22)
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
  refine ⟨m23,r20 (r21 (r22 (.done _))),l23,(go_mem _ _ _ _ _).trans mem,?_,?_⟩
  all_goals simp (disch := decide) only [go_other,m23,m22,m21,m20,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp]

end Libp2p.StreamNew.RISCV64
