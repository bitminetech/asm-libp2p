import Proofs.GSRpcRISCV64Shifts
import Proofs.YamuxEmitRISCV64Words
import Proofs.YamuxEmitRISCV64Branch
noncomputable section
namespace Libp2p.YamuxEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte)
open IdxFind.RISCV64 (reg28 put28)
variable {m n : Machine} {rs : List Record} {z : Spot}

theorem step_resetCall (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.resetCall,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k24,k25,k26,ext⟩ := cur
  have l27 : Live c p s t 27 := f.live e pc
  let m27 := t
  have cond : bit g.flags 32 ∧ ¬g.room c.q < 12 := ok
  have valid : Ready c.q g := e.valid _ _ path
  have gap : c.actions+c.q.skip+c.q.capacity - c.buffers.pos c.q g = g.room c.q := by
    simp only [Call.buffers,Addresses.pos,Cursor.pos,Cursor.room]; bv_omega
  have src27 : m27.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex27 := ShellSize.RISCV64.execute_andi (prepared c.base 27 m27) _ (.Regidx 21) (.Regidx 5) 32 _
    (reg21 _ _ ((prepare_read (by decide)).trans src27)) (put5 _ _)
  let m28 := advanceRegister c.base 27 m27 .x5 (g.flags &&& 32#64)
  obtain ⟨h27,l28⟩ := l27.writeReg (j:=28) e .x5 (g.flags &&& 32#64) rfl (by decide) rfl ex27
  have r27 : Recorded c (event c.base 27) m27 m28 := h27.recorded rfl
  have lhs28 : m28.regs.get? .x5 = some ((g.flags &&& 32#64)) := by
    simp (disch := decide) only [m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have br28 := branch28 e l28 lhs28
  dsimp only at br28
  have test28 : ¬((g.flags &&& 32#64) = 0#64) := by simpa [bit] using cond.1
  erw [if_neg test28] at br28
  let m29 := proceed c.base 28 m28
  obtain ⟨h28,l29⟩ := l28.fall (j:=29) e rfl br28
  have r28 : Recorded c (event c.base 28) m28 m29 := h28.recorded rfl
  have lhs29 : m29.regs.get? .x20 = some ((c.actions+c.q.skip+c.q.capacity)) := by
    simp (disch := decide) only [m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have rhs29 : m29.regs.get? .x19 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex29 := Observed.RISCV64.execute_sub (prepared c.base 29 m29) _ (.Regidx 19) (.Regidx 20) (.Regidx 5) _ _
    (reg20 _ _ ((prepare_read (by decide)).trans lhs29)) (reg19 _ _ ((prepare_read (by decide)).trans rhs29)) (put5 _ _)
  let m30 := advanceRegister c.base 29 m29 .x5 ((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))
  obtain ⟨h29,l30⟩ := l29.writeReg (j:=30) e .x5 ((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) rfl (by decide) rfl ex29
  have r29 : Recorded c (event c.base 29) m29 m30 := h29.recorded rfl
  have ex30 := Observed.RISCV64.execute_addi (prepared c.base 30 m30) _ (.Regidx 0) (.Regidx 6) 12 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 30 m30) = .ok 0#64 _ from rfl) (put6 _ _)
  let m31 := advanceRegister c.base 30 m30 .x6 (12#64)
  obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x6 (12#64) rfl (by decide) rfl ex30
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  have lhs31 : m31.regs.get? .x5 = some (((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have rhs31 : m31.regs.get? .x6 = some ((12#64)) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have br31 := branch31 e l31 lhs31 rhs31
  dsimp only at br31
  have test31 : ¬((((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))).toNat < ((12#64)).toNat) := by rw [gap]; exact cond.2
  erw [if_neg test31] at br31
  let m32 := proceed c.base 31 m31
  obtain ⟨h31,l32⟩ := l31.fall (j:=32) e rfl br31
  have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl
  have src32 : m32.regs.get? .x19 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex32 := Observed.RISCV64.execute_addi (prepared c.base 32 m32) _ (.Regidx 19) (.Regidx 10) 0 _
    (reg19 _ _ ((prepare_read (by decide)).trans src32)) (put10 _ _)
  let m33 := advanceRegister c.base 32 m32 .x10 ((c.buffers.pos c.q g) + 0#64)
  obtain ⟨h32,l33⟩ := l32.writeReg (j:=33) e .x10 ((c.buffers.pos c.q g) + 0#64) rfl (by decide) rfl ex32
  have r32 : Recorded c (event c.base 32) m32 m33 := h32.recorded rfl
  have ex33 := Observed.RISCV64.execute_addi (prepared c.base 33 m33) _ (.Regidx 0) (.Regidx 11) 1 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 33 m33) = .ok 0#64 _ from rfl) (put11 _ _)
  let m34 := advanceRegister c.base 33 m33 .x11 (1#64)
  obtain ⟨h33,l34⟩ := l33.writeReg (j:=34) e .x11 (1#64) rfl (by decide) rfl ex33
  have r33 : Recorded c (event c.base 33) m33 m34 := h33.recorded rfl
  have ex34 := Observed.RISCV64.execute_addi (prepared c.base 34 m34) _ (.Regidx 0) (.Regidx 12) 8 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 34 m34) = .ok 0#64 _ from rfl) (put12 _ _)
  let m35 := advanceRegister c.base 34 m34 .x12 (8#64)
  obtain ⟨h34,l35⟩ := l34.writeReg (j:=35) e .x12 (8#64) rfl (by decide) rfl ex34
  have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
  have src35 : m35.regs.get? .x22 = some (c.q.id) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex35 := Observed.RISCV64.execute_addi (prepared c.base 35 m35) _ (.Regidx 22) (.Regidx 13) 0 _
    (reg22 _ _ ((prepare_read (by decide)).trans src35)) (put13 _ _)
  let m36 := advanceRegister c.base 35 m35 .x13 (c.q.id + 0#64)
  obtain ⟨h35,l36⟩ := l35.writeReg (j:=36) e .x13 (c.q.id + 0#64) rfl (by decide) rfl ex35
  have r35 : Recorded c (event c.base 35) m35 m36 := h35.recorded rfl
  have ex36 := Observed.RISCV64.execute_addi (prepared c.base 36 m36) _ (.Regidx 0) (.Regidx 14) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 36 m36) = .ok 0#64 _ from rfl) (put14 _ _)
  let m37 := advanceRegister c.base 36 m36 .x14 (0#64)
  obtain ⟨h36,l37⟩ := l36.writeReg (j:=37) e .x14 (0#64) rfl (by decide) rfl ex36
  have r36 : Recorded c (event c.base 36) m36 m37 := h36.recorded rfl
  have ptr37 : m37.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val37 : m37.regs.get? .x11 = some ((1#64)) := by
    simp (disch := decide) only [m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m38 := storeAdvanced p c.base 37 m37 (c.frame+112) ((1#64))
  have ok37 : c.writable (c.frame+112) := .inl ⟨112,by decide,by decide,rfl⟩
  obtain ⟨h37,l38⟩ := l37.store (j:=38) (word:=(1#64)) (ptr:=c.frame) (a:=c.frame+112) e
    (.Regidx 11) (.Regidx 2) 112 rfl ok37 (alignWrite e ok37) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr37))
    (reg11 _ _ ((prepare_read (by decide)).trans val37)) rfl
  have r37 : Recorded c (event c.base 37 (some (c.frame+112,8))) m37 m38 := by
    apply h37.recorded
    change event c.base 37 ((m37.regs.get? .x2).map (fun y => (y + (112#64),8))) = _
    rw [ptr37]; rfl
  have prior37 : Delta p c.rest t m37 := (Delta.refl p c.rest t).same rfl
  have delta37 : Delta p c.rest t m38 :=
    (Delta.set e prior37 ok37 (tailWord c 112 (by decide) (by decide)) ((1#64))).same rfl
  have ptr38 : m38.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val38 : m38.regs.get? .x12 = some ((8#64)) := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m39 := storeAdvanced p c.base 38 m38 (c.frame+120) ((8#64))
  have ok38 : c.writable (c.frame+120) := .inl ⟨120,by decide,by decide,rfl⟩
  obtain ⟨h38,l39⟩ := l38.store (j:=39) (word:=(8#64)) (ptr:=c.frame) (a:=c.frame+120) e
    (.Regidx 12) (.Regidx 2) 120 rfl ok38 (alignWrite e ok38) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr38))
    (reg12 _ _ ((prepare_read (by decide)).trans val38)) rfl
  have r38 : Recorded c (event c.base 38 (some (c.frame+120,8))) m38 m39 := by
    apply h38.recorded
    change event c.base 38 ((m38.regs.get? .x2).map (fun y => (y + (120#64),8))) = _
    rw [ptr38]; rfl
  have prior38 : Delta p c.rest t m38 := delta37.same rfl
  have delta38 : Delta p c.rest t m39 :=
    (Delta.set e prior38 ok38 (tailWord c 120 (by decide) (by decide)) ((8#64))).same rfl
  have ptr39 : m39.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val39 : m39.regs.get? .x13 = some ((c.q.id + 0#64)) := by
    simp (disch := decide) only [m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m40 := storeAdvanced p c.base 39 m39 (c.frame+128) ((c.q.id + 0#64))
  have ok39 : c.writable (c.frame+128) := .inl ⟨128,by decide,by decide,rfl⟩
  obtain ⟨h39,l40⟩ := l39.store (j:=40) (word:=(c.q.id + 0#64)) (ptr:=c.frame) (a:=c.frame+128) e
    (.Regidx 13) (.Regidx 2) 128 rfl ok39 (alignWrite e ok39) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr39))
    (reg13 _ _ ((prepare_read (by decide)).trans val39)) rfl
  have r39 : Recorded c (event c.base 39 (some (c.frame+128,8))) m39 m40 := by
    apply h39.recorded
    change event c.base 39 ((m39.regs.get? .x2).map (fun y => (y + (128#64),8))) = _
    rw [ptr39]; rfl
  have prior39 : Delta p c.rest t m39 := delta38.same rfl
  have delta39 : Delta p c.rest t m40 :=
    (Delta.set e prior39 ok39 (tailWord c 128 (by decide) (by decide)) ((c.q.id + 0#64))).same rfl
  have ptr40 : m40.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val40 : m40.regs.get? .x14 = some ((0#64)) := by
    simp (disch := decide) only [m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m41 := storeAdvanced p c.base 40 m40 (c.frame+136) ((0#64))
  have ok40 : c.writable (c.frame+136) := .inl ⟨136,by decide,by decide,rfl⟩
  obtain ⟨h40,l41⟩ := l40.store (j:=41) (word:=(0#64)) (ptr:=c.frame) (a:=c.frame+136) e
    (.Regidx 14) (.Regidx 2) 136 rfl ok40 (alignWrite e ok40) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr40))
    (reg14 _ _ ((prepare_read (by decide)).trans val40)) rfl
  have r40 : Recorded c (event c.base 40 (some (c.frame+136,8))) m40 m41 := by
    apply h40.recorded
    change event c.base 40 ((m40.regs.get? .x2).map (fun y => (y + (136#64),8))) = _
    rw [ptr40]; rfl
  have prior40 : Delta p c.rest t m40 := delta39.same rfl
  have delta40 : Delta p c.rest t m41 :=
    (Delta.set e prior40 ok40 (tailWord c 136 (by decide) (by decide)) ((0#64))).same rfl
  have ptr41 : m41.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val41 : m41.regs.get? .x10 = some (((c.buffers.pos c.q g) + 0#64)) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m42 := storeAdvanced p c.base 41 m41 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))
  have ok41 : c.writable (c.frame+160) := .inl ⟨160,by decide,by decide,rfl⟩
  obtain ⟨h41,l42⟩ := l41.store (j:=42) (word:=((c.buffers.pos c.q g) + 0#64)) (ptr:=c.frame) (a:=c.frame+160) e
    (.Regidx 10) (.Regidx 2) 160 rfl ok41 (alignWrite e ok41) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr41))
    (reg10 _ _ ((prepare_read (by decide)).trans val41)) rfl
  have r41 : Recorded c (event c.base 41 (some (c.frame+160,8))) m41 m42 := by
    apply h41.recorded
    change event c.base 41 ((m41.regs.get? .x2).map (fun y => (y + (160#64),8))) = _
    rw [ptr41]; rfl
  have prior41 : Delta p c.rest t m41 := delta40.same rfl
  have delta41 : Delta p c.rest t m42 :=
    (Delta.set e prior41 ok41 (tailWord c 160 (by decide) (by decide)) (((c.buffers.pos c.q g) + 0#64))).same rfl
  have src42 : m42.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex42 := Observed.RISCV64.execute_addi (prepared c.base 42 m42) _ (.Regidx 2) (.Regidx 10) 112 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src42)) (put10 _ _)
  let m43 := advanceRegister c.base 42 m42 .x10 (c.frame + 112#64)
  obtain ⟨h42,l43⟩ := l42.writeReg (j:=43) e .x10 (c.frame + 112#64) rfl (by decide) rfl ex42
  have r42 : Recorded c (event c.base 42) m42 m43 := h42.recorded rfl
  have src43 : m43.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex43 := Observed.RISCV64.execute_addi (prepared c.base 43 m43) _ (.Regidx 2) (.Regidx 11) 120 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src43)) (put11 _ _)
  let m44 := advanceRegister c.base 43 m43 .x11 (c.frame + 120#64)
  obtain ⟨h43,l44⟩ := l43.writeReg (j:=44) e .x11 (c.frame + 120#64) rfl (by decide) rfl ex43
  have r43 : Recorded c (event c.base 43) m43 m44 := h43.recorded rfl
  have src44 : m44.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex44 := Observed.RISCV64.execute_addi (prepared c.base 44 m44) _ (.Regidx 2) (.Regidx 12) 128 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src44)) (put12 _ _)
  let m45 := advanceRegister c.base 44 m44 .x12 (c.frame + 128#64)
  obtain ⟨h44,l45⟩ := l44.writeReg (j:=45) e .x12 (c.frame + 128#64) rfl (by decide) rfl ex44
  have r44 : Recorded c (event c.base 44) m44 m45 := h44.recorded rfl
  have src45 : m45.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex45 := Observed.RISCV64.execute_addi (prepared c.base 45 m45) _ (.Regidx 2) (.Regidx 13) 136 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src45)) (put13 _ _)
  let m46 := advanceRegister c.base 45 m45 .x13 (c.frame + 136#64)
  obtain ⟨h45,l46⟩ := l45.writeReg (j:=46) e .x13 (c.frame + 136#64) rfl (by decide) rfl ex45
  have r45 : Recorded c (event c.base 45) m45 m46 := h45.recorded rfl
  have src46 : m46.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex46 := Observed.RISCV64.execute_addi (prepared c.base 46 m46) _ (.Regidx 2) (.Regidx 14) 144 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src46)) (put14 _ _)
  let m47 := advanceRegister c.base 46 m46 .x14 (c.frame + 144#64)
  obtain ⟨h46,l47⟩ := l46.writeReg (j:=47) e .x14 (c.frame + 144#64) rfl (by decide) rfl ex46
  have r46 : Recorded c (event c.base 46) m46 m47 := h46.recorded rfl
  let m48 := enterD47 c.base m47
  obtain ⟨h47,st⟩ := transferD47 e l47
  have r47 : Recorded c (event c.base 47) m47 m48 := h47.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.receipt c.q ⟨.resetCall,g⟩) m48 :=
    r27 (r28 (r29 (r30 (r31 (r32 (r33 (r34 (r35 (r36 (r37 (r38 (r39 (r40 (r41 (r42 (r43 (r44 (r45 (r46 (r47 (.done _)))))))))))))))))))))
  have regs : registers c m48 (Edge.dst c.q ⟨.resetCall,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD47_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD47_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD47_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD47_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD47_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD47_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD47_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD47_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD47_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
  have args : Args (c.instanceAt ⟨.resetCall,g⟩ (Job.header (.reset (g.pos c.q)))) m48 := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_,?_⟩
    · change (enterD47 c.base m47).regs.get? .x1 = some (c.base+192)
      rw [enterD47,read_put_other _ _ _ _ (by decide),read_put,linkD47]
    · change m48.regs.get? .x2 = some (c.frame)
      simp (disch := decide) only [m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD47_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · change m48.regs.get? .x10 = some (c.frame+112)
      simp (disch := decide) only [m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD47_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · change m48.regs.get? .x11 = some (c.frame+112+8)
      rw [BitVec.add_assoc]
      simp (disch := decide) only [m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD47_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · change m48.regs.get? .x12 = some (c.frame+112+16)
      rw [BitVec.add_assoc]
      simp (disch := decide) only [m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD47_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · intro recVal _
      constructor
      · change m48.regs.get? .x13 = some (c.frame+112+24)
        rw [BitVec.add_assoc]
        simp (disch := decide) only [m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD47_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
      · change m48.regs.get? .x14 = some (c.frame+112+32)
        rw [BitVec.add_assoc]
        simp (disch := decide) only [m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD47_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have back112 : loadWord p m48 (c.frame+112) = (1#64) := by
    erw [sameRead p (show m48.mem = (storeWord p m41 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))).mem from rfl),stackAfter e _ _ ok41 112 160 (by decide) (by decide) rfl]
    erw [sameRead p (show m41.mem = (storeWord p m40 (c.frame+136) ((0#64))).mem from rfl),stackAfter e _ _ ok40 112 136 (by decide) (by decide) rfl]
    erw [sameRead p (show m40.mem = (storeWord p m39 (c.frame+128) ((c.q.id + 0#64))).mem from rfl),stackAfter e _ _ ok39 112 128 (by decide) (by decide) rfl]
    erw [sameRead p (show m39.mem = (storeWord p m38 (c.frame+120) ((8#64))).mem from rfl),stackAfter e _ _ ok38 112 120 (by decide) (by decide) rfl]
    rw [sameRead p (show m38.mem = (storeWord p m37 (c.frame+112) ((1#64))).mem from rfl)]
    exact latest e m37 ok37 ((1#64))
  have back120 : loadWord p m48 (c.frame+120) = (8#64) := by
    erw [sameRead p (show m48.mem = (storeWord p m41 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))).mem from rfl),stackAfter e _ _ ok41 120 160 (by decide) (by decide) rfl]
    erw [sameRead p (show m41.mem = (storeWord p m40 (c.frame+136) ((0#64))).mem from rfl),stackAfter e _ _ ok40 120 136 (by decide) (by decide) rfl]
    erw [sameRead p (show m40.mem = (storeWord p m39 (c.frame+128) ((c.q.id + 0#64))).mem from rfl),stackAfter e _ _ ok39 120 128 (by decide) (by decide) rfl]
    rw [sameRead p (show m39.mem = (storeWord p m38 (c.frame+120) ((8#64))).mem from rfl)]
    exact latest e m38 ok38 ((8#64))
  have back128 : loadWord p m48 (c.frame+128) = (c.q.id + 0#64) := by
    erw [sameRead p (show m48.mem = (storeWord p m41 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))).mem from rfl),stackAfter e _ _ ok41 128 160 (by decide) (by decide) rfl]
    erw [sameRead p (show m41.mem = (storeWord p m40 (c.frame+136) ((0#64))).mem from rfl),stackAfter e _ _ ok40 128 136 (by decide) (by decide) rfl]
    rw [sameRead p (show m40.mem = (storeWord p m39 (c.frame+128) ((c.q.id + 0#64))).mem from rfl)]
    exact latest e m39 ok39 ((c.q.id + 0#64))
  have back136 : loadWord p m48 (c.frame+136) = (0#64) := by
    erw [sameRead p (show m48.mem = (storeWord p m41 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))).mem from rfl),stackAfter e _ _ ok41 136 160 (by decide) (by decide) rfl]
    rw [sameRead p (show m41.mem = (storeWord p m40 (c.frame+136) ((0#64))).mem from rfl)]
    exact latest e m40 ok40 ((0#64))
  have back160 : loadWord p m48 (c.frame+160) = ((c.buffers.pos c.q g) + 0#64) := by
    rw [sameRead p (show m48.mem = (storeWord p m41 (c.frame+160) (((c.buffers.pos c.q g) + 0#64))).mem from rfl)]
    exact latest e m41 ok41 (((c.buffers.pos c.q g) + 0#64))
  have pack : packed (c.instanceAt ⟨.resetCall,g⟩ (Job.header (.reset (g.pos c.q)))) (loadWord p m48) c.buffers.args := by
    have arg : c.buffers.args = c.frame+112 := rfl
    simp only [packed,Call.instanceAt,context,arg,BitVec.add_assoc,
      show (112 : Word)+8 = 120 by decide,show (112 : Word)+16 = 128 by decide,
      show (112 : Word)+24 = 136 by decide]
    rw [back112,back120,back128,back136]
    simp [Record.header,opening,grant,writing]
  have frameOut : Frame c p s m48 := f.more e st (delta41.same rfl)
  have same : Agree p c.scratch (beforeCall c p s rs ⟨.resetCall,g⟩) m48 := by
    rw [modelCall]
    exact Delta.same (P:=c.scratch) (((((agree.localStore (localWord e 112 (by decide) (by decide)) ((1#64))).localStore (localWord e 120 (by decide) (by decide)) ((8#64))).localStore (localWord e 128 (by decide) (by decide)) ((c.q.id + 0#64))).localStore (localWord e 136 (by decide) (by decide)) ((0#64))).localStore (localWord e 160 (by decide) (by decide)) (((c.buffers.pos c.q g) + 0#64))) rfl
  have pos : ∀ r, (Job.header (.reset (g.pos c.q))) = .header r → loadWord p m48 (c.buffers.args+48) = c.buffers.pos c.q g := by
    intro r eq
    simpa [Call.buffers,BitVec.add_assoc] using back160
  obtain ⟨u,call,next⟩ := continueCall e path ok (j:=(Job.header (.reset (g.pos c.q)))) rfl frameOut regs args pack pos same
  exact ⟨u,⟨m48,seg,call⟩,next⟩

end Libp2p.YamuxEmit.RISCV64
