import Proofs.GSRpcRISCV64Shifts
import Proofs.MplexEmitRISCV64Format
import Proofs.MplexEmitRISCV64Branch
noncomputable section
namespace Libp2p.MplexEmit.RISCV64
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


open SeenFind (AtByte)
open IdxFind.RISCV64 (reg30 put30)
variable {m n : Machine} {rs : List Record} {z : Spot}

theorem startOpen (e : Boundary c p s) (g : Cursor)
    (ok : (⟨.openCall,g⟩ : Edge).ok c.q)
    (inv : Inv c p s rs ⟨.syn,g⟩ t) :
    ∃ y, Segment c.base c.caller t (block c.base c.state c.frame c.request c.actions c.receipt c.q g 0 0 [34, 35, 36, 37, 38, 39, 40, 41, 42, 43]) y ∧
      DigitsInv c p s g (model c p s rs ⟨.syn,g⟩) false 0 c.q.id y := by
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k25,k26,ext⟩ := cur
  have l34 : Live c p s t 34 := f.live e pc
  change t.regs.get? .x19 = some (c.buffers.pos c.q g) at k19
  let m34 := t
  have cond : bit g.flags 2 ∧ ¬g.room c.q < 48 := ok
  have gap : c.actions+c.q.skip+c.q.capacity - c.buffers.pos c.q g = g.room c.q := by
    simp only [Call.buffers,Addresses.pos,Cursor.pos,Cursor.room]; bv_omega
  have src34 : m34.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have ex34 := ShellSize.RISCV64.execute_andi (prepared c.base 34 m34) _ (.Regidx 21) (.Regidx 5) 2 _
    (reg21 _ _ ((prepare_read (by decide)).trans src34)) (put5 _ _)
  let m35 := advanceRegister c.base 34 m34 .x5 (g.flags &&& 2#64)
  obtain ⟨h34,l35⟩ := l34.writeReg (j:=35) e .x5 (g.flags &&& 2#64) rfl (by decide) rfl ex34
  have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
  have lhs35 : m35.regs.get? .x5 = some ((g.flags &&& 2#64)) := by
    simp (disch := decide) only [m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have br35 := branch35 e l35 lhs35
  dsimp only at br35
  have test35 : ¬((g.flags &&& 2#64) = 0#64) := by simpa [bit] using cond.1
  erw [if_neg test35] at br35
  let m36 := proceed c.base 35 m35
  obtain ⟨h35,l36⟩ := l35.fall (j:=36) e rfl br35
  have r35 : Recorded c (event c.base 35) m35 m36 := h35.recorded rfl
  have lhs36 : m36.regs.get? .x20 = some ((c.actions+c.q.skip+c.q.capacity)) := by
    simp (disch := decide) only [m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have rhs36 : m36.regs.get? .x19 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have ex36 := Observed.RISCV64.execute_sub (prepared c.base 36 m36) _ (.Regidx 19) (.Regidx 20) (.Regidx 5) _ _
    (reg20 _ _ ((prepare_read (by decide)).trans lhs36)) (reg19 _ _ ((prepare_read (by decide)).trans rhs36)) (put5 _ _)
  let m37 := advanceRegister c.base 36 m36 .x5 ((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))
  obtain ⟨h36,l37⟩ := l36.writeReg (j:=37) e .x5 ((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) rfl (by decide) rfl ex36
  have r36 : Recorded c (event c.base 36) m36 m37 := h36.recorded rfl
  have ex37 := Observed.RISCV64.execute_addi (prepared c.base 37 m37) _ (.Regidx 0) (.Regidx 6) 48 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 37 m37) = .ok 0#64 _ from rfl) (put6 _ _)
  let m38 := advanceRegister c.base 37 m37 .x6 (48#64)
  obtain ⟨h37,l38⟩ := l37.writeReg (j:=38) e .x6 (48#64) rfl (by decide) rfl ex37
  have r37 : Recorded c (event c.base 37) m37 m38 := h37.recorded rfl
  have lhs38 : m38.regs.get? .x5 = some (((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))) := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have rhs38 : m38.regs.get? .x6 = some ((48#64)) := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have br38 := branch38 e l38 lhs38 rhs38
  dsimp only at br38
  have test38 : ¬((((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))).toNat < ((48#64)).toNat) := by rw [gap]; exact cond.2
  erw [if_neg test38] at br38
  let m39 := proceed c.base 38 m38
  obtain ⟨h38,l39⟩ := l38.fall (j:=39) e rfl br38
  have r38 : Recorded c (event c.base 38) m38 m39 := h38.recorded rfl
  have ex39 := Observed.RISCV64.execute_addi (prepared c.base 39 m39) _ (.Regidx 0) (.Regidx 23) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 39 m39) = .ok 0#64 _ from rfl) (put23 _ _)
  let m40 := advanceRegister c.base 39 m39 .x23 (0#64)
  obtain ⟨h39,l40⟩ := l39.writeReg (j:=40) e .x23 (0#64) rfl (by decide) rfl ex39
  have r39 : Recorded c (event c.base 39) m39 m40 := h39.recorded rfl
  have ex40 := Observed.RISCV64.execute_addi (prepared c.base 40 m40) _ (.Regidx 0) (.Regidx 24) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 40 m40) = .ok 0#64 _ from rfl) (put24 _ _)
  let m41 := advanceRegister c.base 40 m40 .x24 (0#64)
  obtain ⟨h40,l41⟩ := l40.writeReg (j:=41) e .x24 (0#64) rfl (by decide) rfl ex40
  have r40 : Recorded c (event c.base 40) m40 m41 := h40.recorded rfl
  have src41 : m41.regs.get? .x22 = some (c.q.id) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have ex41 := Observed.RISCV64.execute_addi (prepared c.base 41 m41) _ (.Regidx 22) (.Regidx 5) 0 _
    (reg22 _ _ ((prepare_read (by decide)).trans src41)) (put5 _ _)
  let m42 := advanceRegister c.base 41 m41 .x5 (c.q.id + 0#64)
  obtain ⟨h41,l42⟩ := l41.writeReg (j:=42) e .x5 (c.q.id + 0#64) rfl (by decide) rfl ex41
  have r41 : Recorded c (event c.base 41) m41 m42 := h41.recorded rfl
  have ex42 := Observed.RISCV64.execute_addi (prepared c.base 42 m42) _ (.Regidx 0) (.Regidx 7) 10 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 42 m42) = .ok 0#64 _ from rfl) (put7 _ _)
  let m43 := advanceRegister c.base 42 m42 .x7 (10#64)
  obtain ⟨h42,l43⟩ := l42.writeReg (j:=43) e .x7 (10#64) rfl (by decide) rfl ex42
  have r42 : Recorded c (event c.base 42) m42 m43 := h42.recorded rfl
  have src43 : m43.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have ex43 := Observed.RISCV64.execute_addi (prepared c.base 43 m43) _ (.Regidx 2) (.Regidx 30) 112 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src43)) (put30 _ _)
  let m44 := advanceRegister c.base 43 m43 .x30 (c.frame + 112#64)
  obtain ⟨h43,l44⟩ := l43.writeReg (j:=44) e .x30 (c.frame + 112#64) rfl (by decide) rfl ex43
  have r43 : Recorded c (event c.base 43) m43 m44 := h43.recorded rfl
  have seg : Segment c.base c.caller t (block c.base c.state c.frame c.request c.actions c.receipt c.q g 0 0 [34, 35, 36, 37, 38, 39, 40, 41, 42, 43]) m44 :=
    r34 (r35 (r36 (r37 (r38 (r39 (r40 (r41 (r42 (r43 (.done _))))))))))
  refine ⟨m44,seg,f.same l44.stable rfl,Delta.same (P:=c.scratch) agree rfl,l44.pc,?_⟩
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  · simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  · simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  · simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  · simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  · simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  · simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  · simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  · simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  · simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  · simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  · simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  · simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  · simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl

end Libp2p.MplexEmit.RISCV64
