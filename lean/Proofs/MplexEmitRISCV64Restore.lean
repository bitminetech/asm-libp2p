import Proofs.MplexEmitRISCV64Branch
import Proofs.MplexEmitRISCV64Link
import Proofs.MplexEmitRISCV64Words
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
variable {m n : Machine} {rs : List Record} {z : Spot}

def ending (c : Call) (g : Cursor) :=
  ([152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167] : List (Fin 168)).map
    (observation c.base c.state c.frame c.request c.actions c.receipt 0 0 c.q g)

theorem restore (e : Boundary c p s) (g : Cursor) (f : Frame c p s t)
    (l152 : Live c p s t 152) (sp : t.regs.get? .x2 = some c.frame) :
    ∃ u, Segment c.base c.caller t (ending c g) u ∧ Final c p s u ∧ u.mem = t.mem := by
  let m152 := t
  have ex152 := Observed.RISCV64.execute_addi (prepared c.base 152 m152) _ (.Regidx 0) (.Regidx 10) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 152 m152) = .ok 0#64 _ from rfl) (put10 _ _)
  let m153 := advanceRegister c.base 152 m152 .x10 (0#64)
  obtain ⟨h152,l153⟩ := l152.writeReg (j:=153) e .x10 (0#64) rfl (by decide) rfl ex152
  have r152 : Recorded c (event c.base 152) m152 m153 := h152.recorded rfl
  have ptr153 : m153.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok153 : c.readable (c.frame) 8 := .inl ⟨rfl,.inl (.inl ⟨0,by decide,by decide,by simp [word]⟩)⟩
  have read153 : loadWord p m153 (c.frame) = c.caller := by
    exact Option.some.inj (f.stack.x1.symm.trans e.returnPtr)
  let m154 := advanceRegister c.base 153 m153 .x1 (c.caller)
  obtain ⟨h153,l154⟩ := l153.load (j:=154) (ptr:=c.frame) (a:=c.frame) (word:=c.caller) e
    (.Regidx 2) (.Regidx 1) 0 .x1 id rfl ok153 (alignRead e ok153) (BitVec.add_zero _)
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr153))
    read153 write_x1 rfl (by decide) rfl
  have r153 : Recorded c (event c.base 153 (some (c.frame,8))) m153 m154 := by
    apply h153.recorded
    change event c.base 153 ((m153.regs.get? .x2).map (fun y => (y + (0#64),8))) = _
    rw [ptr153]; simp
  have ptr154 : m154.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok154 : c.readable (c.frame+8) 8 := .inl ⟨rfl,.inl (.inl ⟨8,by decide,by decide,rfl⟩)⟩
  have read154 : loadWord p m154 (c.frame+8) = loadWord p t (c.frame+8) := by
    rfl
  let m155 := advanceRegister c.base 154 m154 .x8 (loadWord p t (c.frame+8))
  obtain ⟨h154,l155⟩ := l154.load (j:=155) (ptr:=c.frame) (a:=c.frame+8) (word:=loadWord p t (c.frame+8)) e
    (.Regidx 2) (.Regidx 8) 8 .x8 id rfl ok154 (alignRead e ok154) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr154))
    read154 put8 rfl (by decide) rfl
  have r154 : Recorded c (event c.base 154 (some (c.frame+8,8))) m154 m155 := by
    apply h154.recorded
    change event c.base 154 ((m154.regs.get? .x2).map (fun y => (y + (8#64),8))) = _
    rw [ptr154]; rfl
  have ptr155 : m155.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok155 : c.readable (c.frame+16) 8 := .inl ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩)⟩
  have read155 : loadWord p m155 (c.frame+16) = loadWord p t (c.frame+16) := by
    rfl
  let m156 := advanceRegister c.base 155 m155 .x9 (loadWord p t (c.frame+16))
  obtain ⟨h155,l156⟩ := l155.load (j:=156) (ptr:=c.frame) (a:=c.frame+16) (word:=loadWord p t (c.frame+16)) e
    (.Regidx 2) (.Regidx 9) 16 .x9 id rfl ok155 (alignRead e ok155) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr155))
    read155 put9 rfl (by decide) rfl
  have r155 : Recorded c (event c.base 155 (some (c.frame+16,8))) m155 m156 := by
    apply h155.recorded
    change event c.base 155 ((m155.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr155]; rfl
  have ptr156 : m156.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m156,m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok156 : c.readable (c.frame+24) 8 := .inl ⟨rfl,.inl (.inl ⟨24,by decide,by decide,rfl⟩)⟩
  have read156 : loadWord p m156 (c.frame+24) = loadWord p t (c.frame+24) := by
    rfl
  let m157 := advanceRegister c.base 156 m156 .x18 (loadWord p t (c.frame+24))
  obtain ⟨h156,l157⟩ := l156.load (j:=157) (ptr:=c.frame) (a:=c.frame+24) (word:=loadWord p t (c.frame+24)) e
    (.Regidx 2) (.Regidx 18) 24 .x18 id rfl ok156 (alignRead e ok156) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr156))
    read156 put18 rfl (by decide) rfl
  have r156 : Recorded c (event c.base 156 (some (c.frame+24,8))) m156 m157 := by
    apply h156.recorded
    change event c.base 156 ((m156.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr156]; rfl
  have ptr157 : m157.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok157 : c.readable (c.frame+32) 8 := .inl ⟨rfl,.inl (.inl ⟨32,by decide,by decide,rfl⟩)⟩
  have read157 : loadWord p m157 (c.frame+32) = loadWord p t (c.frame+32) := by
    rfl
  let m158 := advanceRegister c.base 157 m157 .x19 (loadWord p t (c.frame+32))
  obtain ⟨h157,l158⟩ := l157.load (j:=158) (ptr:=c.frame) (a:=c.frame+32) (word:=loadWord p t (c.frame+32)) e
    (.Regidx 2) (.Regidx 19) 32 .x19 id rfl ok157 (alignRead e ok157) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr157))
    read157 put19 rfl (by decide) rfl
  have r157 : Recorded c (event c.base 157 (some (c.frame+32,8))) m157 m158 := by
    apply h157.recorded
    change event c.base 157 ((m157.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr157]; rfl
  have ptr158 : m158.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok158 : c.readable (c.frame+40) 8 := .inl ⟨rfl,.inl (.inl ⟨40,by decide,by decide,rfl⟩)⟩
  have read158 : loadWord p m158 (c.frame+40) = loadWord p t (c.frame+40) := by
    rfl
  let m159 := advanceRegister c.base 158 m158 .x20 (loadWord p t (c.frame+40))
  obtain ⟨h158,l159⟩ := l158.load (j:=159) (ptr:=c.frame) (a:=c.frame+40) (word:=loadWord p t (c.frame+40)) e
    (.Regidx 2) (.Regidx 20) 40 .x20 id rfl ok158 (alignRead e ok158) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr158))
    read158 put20 rfl (by decide) rfl
  have r158 : Recorded c (event c.base 158 (some (c.frame+40,8))) m158 m159 := by
    apply h158.recorded
    change event c.base 158 ((m158.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr158]; rfl
  have ptr159 : m159.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok159 : c.readable (c.frame+48) 8 := .inl ⟨rfl,.inl (.inl ⟨48,by decide,by decide,rfl⟩)⟩
  have read159 : loadWord p m159 (c.frame+48) = loadWord p t (c.frame+48) := by
    rfl
  let m160 := advanceRegister c.base 159 m159 .x21 (loadWord p t (c.frame+48))
  obtain ⟨h159,l160⟩ := l159.load (j:=160) (ptr:=c.frame) (a:=c.frame+48) (word:=loadWord p t (c.frame+48)) e
    (.Regidx 2) (.Regidx 21) 48 .x21 id rfl ok159 (alignRead e ok159) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr159))
    read159 put21 rfl (by decide) rfl
  have r159 : Recorded c (event c.base 159 (some (c.frame+48,8))) m159 m160 := by
    apply h159.recorded
    change event c.base 159 ((m159.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr159]; rfl
  have ptr160 : m160.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m160,m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok160 : c.readable (c.frame+56) 8 := .inl ⟨rfl,.inl (.inl ⟨56,by decide,by decide,rfl⟩)⟩
  have read160 : loadWord p m160 (c.frame+56) = loadWord p t (c.frame+56) := by
    rfl
  let m161 := advanceRegister c.base 160 m160 .x22 (loadWord p t (c.frame+56))
  obtain ⟨h160,l161⟩ := l160.load (j:=161) (ptr:=c.frame) (a:=c.frame+56) (word:=loadWord p t (c.frame+56)) e
    (.Regidx 2) (.Regidx 22) 56 .x22 id rfl ok160 (alignRead e ok160) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr160))
    read160 put22 rfl (by decide) rfl
  have r160 : Recorded c (event c.base 160 (some (c.frame+56,8))) m160 m161 := by
    apply h160.recorded
    change event c.base 160 ((m160.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [ptr160]; rfl
  have ptr161 : m161.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m161,m160,m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok161 : c.readable (c.frame+64) 8 := .inl ⟨rfl,.inl (.inl ⟨64,by decide,by decide,rfl⟩)⟩
  have read161 : loadWord p m161 (c.frame+64) = loadWord p t (c.frame+64) := by
    rfl
  let m162 := advanceRegister c.base 161 m161 .x23 (loadWord p t (c.frame+64))
  obtain ⟨h161,l162⟩ := l161.load (j:=162) (ptr:=c.frame) (a:=c.frame+64) (word:=loadWord p t (c.frame+64)) e
    (.Regidx 2) (.Regidx 23) 64 .x23 id rfl ok161 (alignRead e ok161) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr161))
    read161 put23 rfl (by decide) rfl
  have r161 : Recorded c (event c.base 161 (some (c.frame+64,8))) m161 m162 := by
    apply h161.recorded
    change event c.base 161 ((m161.regs.get? .x2).map (fun y => (y + (64#64),8))) = _
    rw [ptr161]; rfl
  have ptr162 : m162.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m162,m161,m160,m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok162 : c.readable (c.frame+72) 8 := .inl ⟨rfl,.inl (.inl ⟨72,by decide,by decide,rfl⟩)⟩
  have read162 : loadWord p m162 (c.frame+72) = loadWord p t (c.frame+72) := by
    rfl
  let m163 := advanceRegister c.base 162 m162 .x24 (loadWord p t (c.frame+72))
  obtain ⟨h162,l163⟩ := l162.load (j:=163) (ptr:=c.frame) (a:=c.frame+72) (word:=loadWord p t (c.frame+72)) e
    (.Regidx 2) (.Regidx 24) 72 .x24 id rfl ok162 (alignRead e ok162) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr162))
    read162 put24 rfl (by decide) rfl
  have r162 : Recorded c (event c.base 162 (some (c.frame+72,8))) m162 m163 := by
    apply h162.recorded
    change event c.base 162 ((m162.regs.get? .x2).map (fun y => (y + (72#64),8))) = _
    rw [ptr162]; rfl
  have ptr163 : m163.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m163,m162,m161,m160,m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok163 : c.readable (c.frame+80) 8 := .inl ⟨rfl,.inl (.inl ⟨80,by decide,by decide,rfl⟩)⟩
  have read163 : loadWord p m163 (c.frame+80) = loadWord p t (c.frame+80) := by
    rfl
  let m164 := advanceRegister c.base 163 m163 .x25 (loadWord p t (c.frame+80))
  obtain ⟨h163,l164⟩ := l163.load (j:=164) (ptr:=c.frame) (a:=c.frame+80) (word:=loadWord p t (c.frame+80)) e
    (.Regidx 2) (.Regidx 25) 80 .x25 id rfl ok163 (alignRead e ok163) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr163))
    read163 put25 rfl (by decide) rfl
  have r163 : Recorded c (event c.base 163 (some (c.frame+80,8))) m163 m164 := by
    apply h163.recorded
    change event c.base 163 ((m163.regs.get? .x2).map (fun y => (y + (80#64),8))) = _
    rw [ptr163]; rfl
  have ptr164 : m164.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m164,m163,m162,m161,m160,m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok164 : c.readable (c.frame+88) 8 := .inl ⟨rfl,.inl (.inl ⟨88,by decide,by decide,rfl⟩)⟩
  have read164 : loadWord p m164 (c.frame+88) = loadWord p t (c.frame+88) := by
    rfl
  let m165 := advanceRegister c.base 164 m164 .x26 (loadWord p t (c.frame+88))
  obtain ⟨h164,l165⟩ := l164.load (j:=165) (ptr:=c.frame) (a:=c.frame+88) (word:=loadWord p t (c.frame+88)) e
    (.Regidx 2) (.Regidx 26) 88 .x26 id rfl ok164 (alignRead e ok164) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr164))
    read164 put26 rfl (by decide) rfl
  have r164 : Recorded c (event c.base 164 (some (c.frame+88,8))) m164 m165 := by
    apply h164.recorded
    change event c.base 164 ((m164.regs.get? .x2).map (fun y => (y + (88#64),8))) = _
    rw [ptr164]; rfl
  have ptr165 : m165.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m165,m164,m163,m162,m161,m160,m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok165 : c.readable (c.frame+96) 8 := .inl ⟨rfl,.inl (.inl ⟨96,by decide,by decide,rfl⟩)⟩
  have read165 : loadWord p m165 (c.frame+96) = loadWord p t (c.frame+96) := by
    rfl
  let m166 := advanceRegister c.base 165 m165 .x27 (loadWord p t (c.frame+96))
  obtain ⟨h165,l166⟩ := l165.load (j:=166) (ptr:=c.frame) (a:=c.frame+96) (word:=loadWord p t (c.frame+96)) e
    (.Regidx 2) (.Regidx 27) 96 .x27 id rfl ok165 (alignRead e ok165) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr165))
    read165 put27 rfl (by decide) rfl
  have r165 : Recorded c (event c.base 165 (some (c.frame+96,8))) m165 m166 := by
    apply h165.recorded
    change event c.base 165 ((m165.regs.get? .x2).map (fun y => (y + (96#64),8))) = _
    rw [ptr165]; rfl
  have stack : m166.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m166,m165,m164,m163,m162,m161,m160,m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have effect := execute_stack_adjust (prepared c.base 166 m166) c.frame 224#12
    (by rw [prepare_read (by decide)]; exact stack)
  have pop : c.frame + (224#12).signExtend 64 = c.stack := BitVec.sub_add_cancel _ _
  rw [pop] at effect
  let m167 := advanceRegister c.base 166 m166 .x2 c.stack
  obtain ⟨h166,l167⟩ := l166.writeReg (j := 167) e .x2 c.stack rfl (by decide) rfl effect
  have r166 : Recorded c (event c.base 166) m166 m167 := h166.recorded rfl
  have ra : m167.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m167,m166,m165,m164,m163,m162,m161,m160,m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have prep : Stable p s (prepared c.base 167 m167) := l167.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 167 m167) c.caller (sequentialTarget c.base 167)
    (by rw [prepare_read (by decide)]; exact ra) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  let post := returns c.base c.caller m167
  have r167 : Recorded c (event c.base 167) m167 post :=
    InstructionEdge.recorded (l167.step e ret (read_put _ _ _)) rfl
  have kept (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      post.regs.get? r = m167.regs.get? r := by
    rw [show post = returns c.base c.caller m167 from rfl,returns,read_put_other _ _ _ _ pc,
      read_put_other _ _ _ _ next,prepare_read next]
  have seg : Segment c.base c.caller t (ending c g) post :=
    r152 (r153 (r154 (r155 (r156 (r157 (r158 (r159 (r160 (r161 (r162 (r163 (r164 (r165 (r166 (r167 (.done _))))))))))))))))
  refine ⟨post,seg,⟨?_,⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,
    (kept .x1 (by decide) (by decide)).trans ra,?_⟩,f.delta.same rfl⟩,rfl⟩
  · rw [kept _ (by decide) (by decide)]
    simp (disch := decide) only [m167,m166,m165,m164,m163,m162,m161,m160,m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  · rw [kept _ (by decide) (by decide)]
    simp (disch := decide) only [m167,m166,m165,m164,m163,m162,m161,m160,m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  · intro r h
    unfold saved at h
    split at h
    · rw [kept _ (by decide) (by decide),f.stack.x8]
      simp (disch := decide) only [m167,m166,m165,m164,m163,m162,m161,m160,m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x9]
      simp (disch := decide) only [m167,m166,m165,m164,m163,m162,m161,m160,m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x18]
      simp (disch := decide) only [m167,m166,m165,m164,m163,m162,m161,m160,m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x19]
      simp (disch := decide) only [m167,m166,m165,m164,m163,m162,m161,m160,m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x20]
      simp (disch := decide) only [m167,m166,m165,m164,m163,m162,m161,m160,m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x21]
      simp (disch := decide) only [m167,m166,m165,m164,m163,m162,m161,m160,m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x22]
      simp (disch := decide) only [m167,m166,m165,m164,m163,m162,m161,m160,m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x23]
      simp (disch := decide) only [m167,m166,m165,m164,m163,m162,m161,m160,m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x24]
      simp (disch := decide) only [m167,m166,m165,m164,m163,m162,m161,m160,m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x25]
      simp (disch := decide) only [m167,m166,m165,m164,m163,m162,m161,m160,m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x26]
      simp (disch := decide) only [m167,m166,m165,m164,m163,m162,m161,m160,m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x27]
      simp (disch := decide) only [m167,m166,m165,m164,m163,m162,m161,m160,m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · contradiction

end Libp2p.MplexEmit.RISCV64
