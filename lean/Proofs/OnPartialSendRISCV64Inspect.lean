import Proofs.OnPartialSendRISCV64Ready
noncomputable section
namespace Libp2p.OnPartialSend.RISCV64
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



theorem inspect (e : Boundary c p s) (l32 : Live c p s t 32) (mem : t.mem = (located c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) :
    ∃ u, Segment c.base c.caller t (inspectPath c) u ∧
      Live c p s u (if topic c.q = 18446744073709551615#64 then 51 else 35) ∧
      u.mem = (located c p s).mem ∧ u.regs.get? .x2 = some c.frame ∧
      u.regs.get? .x13 = some (topic c.q) := by
  let m32 := t
  have ptr32 : m32.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m32,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,BitVec.add_zero] <;> rfl
  have ok32 : c.readable (c.frame+48) 8  := ⟨rfl,.inl (ok48 c)⟩
  have read32 : loadWord p m32 (c.frame+48) = topic c.q := by
    rw [sameRead p mem]; exact latest e _ (ok48 c) _
  let m33 := advanceRegister c.base 32 m32 .x13 (topic c.q)
  obtain ⟨h32,l33⟩ := l32.load (j:=33) (ptr:=c.frame) (a:=c.frame+48) (word:=topic c.q) e
    (.Regidx 2) (.Regidx 13) 48 .x13 id rfl ok32 (alignRead e ok32) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr32))
    read32 put13 rfl (by decide) rfl
  have r32 : Recorded c (event c.base 32 (some (c.frame+48,8))) m32 m33 := by
    apply h32.recorded
    change event c.base 32 ((m32.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr32]; rfl
  have ex33 := Observed.RISCV64.execute_addi (prepared c.base 33 m33) _ (.Regidx 0) (.Regidx 14) 4095 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 33 m33) = .ok 0#64 _ from rfl) (put14 _ _)
  let m34 := advanceRegister c.base 33 m33 .x14 (18446744073709551615#64)
  obtain ⟨h33,l34⟩ := l33.writeReg (j:=34) e .x14 (18446744073709551615#64) rfl (by decide) rfl ex33
  have r33 : Recorded c (event c.base 33) m33 m34 := h33.recorded rfl
  have bl : m34.regs.get? .x13 = some (topic c.q) := by
    simp (disch := decide) only [m34,m33,m32,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,BitVec.add_zero] <;> rfl
  have br : m34.regs.get? .x14 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m34,m33,m32,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,BitVec.add_zero] <;> rfl
  let m35 := go c.base 34 51 m34 (topic c.q = 18446744073709551615#64)
  obtain ⟨h34,l35⟩ := l34.choose (j:=51) (k:=35) e rfl (topic c.q = 18446744073709551615#64) (branch34 e l34 bl br)
  have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
  refine ⟨m35,r32 (r33 (r34 (.done _))),l35,(go_mem _ _ _ _ _).trans mem,?_,?_⟩
  · simp (disch := decide) only [m35,m34,m33,m32,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m35,m34,m33,m32,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,BitVec.add_zero] <;> rfl

end Libp2p.OnPartialSend.RISCV64
