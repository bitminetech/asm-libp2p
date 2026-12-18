import Proofs.QuicEmitRISCV64Words
noncomputable section
namespace Libp2p.QuicEmit.RISCV64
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


attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement

open SeenFind (AtByte)
variable {m n : Machine} {rs : List Record} {z : Spot}

def ending (c : Call) (g : Cursor) :=
  ([162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177] : List (Fin 178)).map
    (observation c.base c.state c.frame c.request c.actions c.q g)

theorem restore (e : Boundary c p s) (g : Cursor) (f : Frame c p s t)
    (l162 : Live c p s t 162) (sp : t.regs.get? .x2 = some c.frame) :
    ∃ u, Segment c.base c.caller t (ending c g) u ∧ Final c p s u ∧ u.mem = t.mem := by
  let m162 := t
  have ex162 := Observed.RISCV64.execute_addi (prepared c.base 162 m162) _ (.Regidx 0) (.Regidx 10) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 162 m162) = .ok 0#64 _ from rfl) (put10 _ _)
  let m163 := advanceRegister c.base 162 m162 .x10 (0#64)
  obtain ⟨h162,l163⟩ := l162.writeReg (j:=163) e .x10 (0#64) rfl (by decide) rfl ex162
  have r162 : Recorded c (event c.base 162) m162 m163 := h162.recorded rfl
  have ptr163 : m163.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok163 : c.readable (c.frame) 8 := ⟨rfl,.inl (.inl ⟨0,by decide,by decide,by simp [word]⟩)⟩
  have read163 : loadWord p m163 (c.frame) = c.caller := by
    exact Option.some.inj (f.stack.x1.symm.trans e.returnPtr)
  let m164 := advanceRegister c.base 163 m163 .x1 (c.caller)
  obtain ⟨h163,l164⟩ := l163.load (j:=164) (ptr:=c.frame) (a:=c.frame) (word:=c.caller) e
    (.Regidx 2) (.Regidx 1) 0 .x1 id rfl ok163 (alignRead e ok163) (BitVec.add_zero _)
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr163))
    read163 write_x1 rfl (by decide) rfl
  have r163 : Recorded c (event c.base 163 (some (c.frame,8))) m163 m164 := by
    apply h163.recorded
    change event c.base 163 ((m163.regs.get? .x2).map (fun y => (y + (0#64),8))) = _
    rw [ptr163]; simp
  have ptr164 : m164.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok164 : c.readable (c.frame+8) 8 := ⟨rfl,.inl (.inl ⟨8,by decide,by decide,rfl⟩)⟩
  have read164 : loadWord p m164 (c.frame+8) = loadWord p t (c.frame+8) := by
    rfl
  let m165 := advanceRegister c.base 164 m164 .x8 (loadWord p t (c.frame+8))
  obtain ⟨h164,l165⟩ := l164.load (j:=165) (ptr:=c.frame) (a:=c.frame+8) (word:=loadWord p t (c.frame+8)) e
    (.Regidx 2) (.Regidx 8) 8 .x8 id rfl ok164 (alignRead e ok164) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr164))
    read164 put8 rfl (by decide) rfl
  have r164 : Recorded c (event c.base 164 (some (c.frame+8,8))) m164 m165 := by
    apply h164.recorded
    change event c.base 164 ((m164.regs.get? .x2).map (fun y => (y + (8#64),8))) = _
    rw [ptr164]; rfl
  have ptr165 : m165.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok165 : c.readable (c.frame+16) 8 := ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩)⟩
  have read165 : loadWord p m165 (c.frame+16) = loadWord p t (c.frame+16) := by
    rfl
  let m166 := advanceRegister c.base 165 m165 .x9 (loadWord p t (c.frame+16))
  obtain ⟨h165,l166⟩ := l165.load (j:=166) (ptr:=c.frame) (a:=c.frame+16) (word:=loadWord p t (c.frame+16)) e
    (.Regidx 2) (.Regidx 9) 16 .x9 id rfl ok165 (alignRead e ok165) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr165))
    read165 put9 rfl (by decide) rfl
  have r165 : Recorded c (event c.base 165 (some (c.frame+16,8))) m165 m166 := by
    apply h165.recorded
    change event c.base 165 ((m165.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr165]; rfl
  have ptr166 : m166.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m166,m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok166 : c.readable (c.frame+24) 8 := ⟨rfl,.inl (.inl ⟨24,by decide,by decide,rfl⟩)⟩
  have read166 : loadWord p m166 (c.frame+24) = loadWord p t (c.frame+24) := by
    rfl
  let m167 := advanceRegister c.base 166 m166 .x18 (loadWord p t (c.frame+24))
  obtain ⟨h166,l167⟩ := l166.load (j:=167) (ptr:=c.frame) (a:=c.frame+24) (word:=loadWord p t (c.frame+24)) e
    (.Regidx 2) (.Regidx 18) 24 .x18 id rfl ok166 (alignRead e ok166) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr166))
    read166 put18 rfl (by decide) rfl
  have r166 : Recorded c (event c.base 166 (some (c.frame+24,8))) m166 m167 := by
    apply h166.recorded
    change event c.base 166 ((m166.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr166]; rfl
  have ptr167 : m167.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok167 : c.readable (c.frame+32) 8 := ⟨rfl,.inl (.inl ⟨32,by decide,by decide,rfl⟩)⟩
  have read167 : loadWord p m167 (c.frame+32) = loadWord p t (c.frame+32) := by
    rfl
  let m168 := advanceRegister c.base 167 m167 .x19 (loadWord p t (c.frame+32))
  obtain ⟨h167,l168⟩ := l167.load (j:=168) (ptr:=c.frame) (a:=c.frame+32) (word:=loadWord p t (c.frame+32)) e
    (.Regidx 2) (.Regidx 19) 32 .x19 id rfl ok167 (alignRead e ok167) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr167))
    read167 put19 rfl (by decide) rfl
  have r167 : Recorded c (event c.base 167 (some (c.frame+32,8))) m167 m168 := by
    apply h167.recorded
    change event c.base 167 ((m167.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr167]; rfl
  have ptr168 : m168.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m168,m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok168 : c.readable (c.frame+40) 8 := ⟨rfl,.inl (.inl ⟨40,by decide,by decide,rfl⟩)⟩
  have read168 : loadWord p m168 (c.frame+40) = loadWord p t (c.frame+40) := by
    rfl
  let m169 := advanceRegister c.base 168 m168 .x20 (loadWord p t (c.frame+40))
  obtain ⟨h168,l169⟩ := l168.load (j:=169) (ptr:=c.frame) (a:=c.frame+40) (word:=loadWord p t (c.frame+40)) e
    (.Regidx 2) (.Regidx 20) 40 .x20 id rfl ok168 (alignRead e ok168) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr168))
    read168 put20 rfl (by decide) rfl
  have r168 : Recorded c (event c.base 168 (some (c.frame+40,8))) m168 m169 := by
    apply h168.recorded
    change event c.base 168 ((m168.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr168]; rfl
  have ptr169 : m169.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m169,m168,m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok169 : c.readable (c.frame+48) 8 := ⟨rfl,.inl (.inl ⟨48,by decide,by decide,rfl⟩)⟩
  have read169 : loadWord p m169 (c.frame+48) = loadWord p t (c.frame+48) := by
    rfl
  let m170 := advanceRegister c.base 169 m169 .x21 (loadWord p t (c.frame+48))
  obtain ⟨h169,l170⟩ := l169.load (j:=170) (ptr:=c.frame) (a:=c.frame+48) (word:=loadWord p t (c.frame+48)) e
    (.Regidx 2) (.Regidx 21) 48 .x21 id rfl ok169 (alignRead e ok169) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr169))
    read169 put21 rfl (by decide) rfl
  have r169 : Recorded c (event c.base 169 (some (c.frame+48,8))) m169 m170 := by
    apply h169.recorded
    change event c.base 169 ((m169.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr169]; rfl
  have ptr170 : m170.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m170,m169,m168,m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok170 : c.readable (c.frame+56) 8 := ⟨rfl,.inl (.inl ⟨56,by decide,by decide,rfl⟩)⟩
  have read170 : loadWord p m170 (c.frame+56) = loadWord p t (c.frame+56) := by
    rfl
  let m171 := advanceRegister c.base 170 m170 .x22 (loadWord p t (c.frame+56))
  obtain ⟨h170,l171⟩ := l170.load (j:=171) (ptr:=c.frame) (a:=c.frame+56) (word:=loadWord p t (c.frame+56)) e
    (.Regidx 2) (.Regidx 22) 56 .x22 id rfl ok170 (alignRead e ok170) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr170))
    read170 put22 rfl (by decide) rfl
  have r170 : Recorded c (event c.base 170 (some (c.frame+56,8))) m170 m171 := by
    apply h170.recorded
    change event c.base 170 ((m170.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [ptr170]; rfl
  have ptr171 : m171.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m171,m170,m169,m168,m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok171 : c.readable (c.frame+64) 8 := ⟨rfl,.inl (.inl ⟨64,by decide,by decide,rfl⟩)⟩
  have read171 : loadWord p m171 (c.frame+64) = loadWord p t (c.frame+64) := by
    rfl
  let m172 := advanceRegister c.base 171 m171 .x23 (loadWord p t (c.frame+64))
  obtain ⟨h171,l172⟩ := l171.load (j:=172) (ptr:=c.frame) (a:=c.frame+64) (word:=loadWord p t (c.frame+64)) e
    (.Regidx 2) (.Regidx 23) 64 .x23 id rfl ok171 (alignRead e ok171) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr171))
    read171 put23 rfl (by decide) rfl
  have r171 : Recorded c (event c.base 171 (some (c.frame+64,8))) m171 m172 := by
    apply h171.recorded
    change event c.base 171 ((m171.regs.get? .x2).map (fun y => (y + (64#64),8))) = _
    rw [ptr171]; rfl
  have ptr172 : m172.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m172,m171,m170,m169,m168,m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok172 : c.readable (c.frame+72) 8 := ⟨rfl,.inl (.inl ⟨72,by decide,by decide,rfl⟩)⟩
  have read172 : loadWord p m172 (c.frame+72) = loadWord p t (c.frame+72) := by
    rfl
  let m173 := advanceRegister c.base 172 m172 .x24 (loadWord p t (c.frame+72))
  obtain ⟨h172,l173⟩ := l172.load (j:=173) (ptr:=c.frame) (a:=c.frame+72) (word:=loadWord p t (c.frame+72)) e
    (.Regidx 2) (.Regidx 24) 72 .x24 id rfl ok172 (alignRead e ok172) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr172))
    read172 put24 rfl (by decide) rfl
  have r172 : Recorded c (event c.base 172 (some (c.frame+72,8))) m172 m173 := by
    apply h172.recorded
    change event c.base 172 ((m172.regs.get? .x2).map (fun y => (y + (72#64),8))) = _
    rw [ptr172]; rfl
  have ptr173 : m173.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m173,m172,m171,m170,m169,m168,m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok173 : c.readable (c.frame+80) 8 := ⟨rfl,.inl (.inl ⟨80,by decide,by decide,rfl⟩)⟩
  have read173 : loadWord p m173 (c.frame+80) = loadWord p t (c.frame+80) := by
    rfl
  let m174 := advanceRegister c.base 173 m173 .x25 (loadWord p t (c.frame+80))
  obtain ⟨h173,l174⟩ := l173.load (j:=174) (ptr:=c.frame) (a:=c.frame+80) (word:=loadWord p t (c.frame+80)) e
    (.Regidx 2) (.Regidx 25) 80 .x25 id rfl ok173 (alignRead e ok173) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr173))
    read173 put25 rfl (by decide) rfl
  have r173 : Recorded c (event c.base 173 (some (c.frame+80,8))) m173 m174 := by
    apply h173.recorded
    change event c.base 173 ((m173.regs.get? .x2).map (fun y => (y + (80#64),8))) = _
    rw [ptr173]; rfl
  have ptr174 : m174.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m174,m173,m172,m171,m170,m169,m168,m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok174 : c.readable (c.frame+88) 8 := ⟨rfl,.inl (.inl ⟨88,by decide,by decide,rfl⟩)⟩
  have read174 : loadWord p m174 (c.frame+88) = loadWord p t (c.frame+88) := by
    rfl
  let m175 := advanceRegister c.base 174 m174 .x26 (loadWord p t (c.frame+88))
  obtain ⟨h174,l175⟩ := l174.load (j:=175) (ptr:=c.frame) (a:=c.frame+88) (word:=loadWord p t (c.frame+88)) e
    (.Regidx 2) (.Regidx 26) 88 .x26 id rfl ok174 (alignRead e ok174) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr174))
    read174 put26 rfl (by decide) rfl
  have r174 : Recorded c (event c.base 174 (some (c.frame+88,8))) m174 m175 := by
    apply h174.recorded
    change event c.base 174 ((m174.regs.get? .x2).map (fun y => (y + (88#64),8))) = _
    rw [ptr174]; rfl
  have ptr175 : m175.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m175,m174,m173,m172,m171,m170,m169,m168,m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok175 : c.readable (c.frame+96) 8 := ⟨rfl,.inl (.inl ⟨96,by decide,by decide,rfl⟩)⟩
  have read175 : loadWord p m175 (c.frame+96) = loadWord p t (c.frame+96) := by
    rfl
  let m176 := advanceRegister c.base 175 m175 .x27 (loadWord p t (c.frame+96))
  obtain ⟨h175,l176⟩ := l175.load (j:=176) (ptr:=c.frame) (a:=c.frame+96) (word:=loadWord p t (c.frame+96)) e
    (.Regidx 2) (.Regidx 27) 96 .x27 id rfl ok175 (alignRead e ok175) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr175))
    read175 put27 rfl (by decide) rfl
  have r175 : Recorded c (event c.base 175 (some (c.frame+96,8))) m175 m176 := by
    apply h175.recorded
    change event c.base 175 ((m175.regs.get? .x2).map (fun y => (y + (96#64),8))) = _
    rw [ptr175]; rfl
  have stack : m176.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m176,m175,m174,m173,m172,m171,m170,m169,m168,m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have effect := execute_stack_adjust (prepared c.base 176 m176) c.frame 144#12
    (by rw [prepare_read (by decide)]; exact stack)
  have pop : c.frame + (144#12).signExtend 64 = c.stack := BitVec.sub_add_cancel _ _
  rw [pop] at effect
  let m177 := advanceRegister c.base 176 m176 .x2 c.stack
  obtain ⟨h176,l177⟩ := l176.writeReg (j := 177) e .x2 c.stack rfl (by decide) rfl effect
  have r176 : Recorded c (event c.base 176) m176 m177 := h176.recorded rfl
  have ra : m177.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m177,m176,m175,m174,m173,m172,m171,m170,m169,m168,m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have prep : Stable p s (prepared c.base 177 m177) := l177.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 177 m177) c.caller (sequentialTarget c.base 177)
    (by rw [prepare_read (by decide)]; exact ra) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  let post := returns c.base c.caller m177
  have r177 : Recorded c (event c.base 177) m177 post :=
    InstructionEdge.recorded (l177.step e ret (read_put _ _ _)) rfl
  have kept (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      post.regs.get? r = m177.regs.get? r := by
    rw [show post = returns c.base c.caller m177 from rfl,returns,read_put_other _ _ _ _ pc,
      read_put_other _ _ _ _ next,prepare_read next]
  have seg : Segment c.base c.caller t (ending c g) post :=
    r162 (r163 (r164 (r165 (r166 (r167 (r168 (r169 (r170 (r171 (r172 (r173 (r174 (r175 (r176 (r177 (.done _))))))))))))))))
  refine ⟨post,seg,⟨?_,⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,
    (kept .x1 (by decide) (by decide)).trans ra,?_⟩,f.delta.same rfl⟩,rfl⟩
  · rw [kept _ (by decide) (by decide)]
    simp (disch := decide) only [m177,m176,m175,m174,m173,m172,m171,m170,m169,m168,m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  · rw [kept _ (by decide) (by decide)]
    simp (disch := decide) only [m177,m176,m175,m174,m173,m172,m171,m170,m169,m168,m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  · intro r h
    unfold saved at h
    split at h
    · rw [kept _ (by decide) (by decide),f.stack.x8]
      simp (disch := decide) only [m177,m176,m175,m174,m173,m172,m171,m170,m169,m168,m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x9]
      simp (disch := decide) only [m177,m176,m175,m174,m173,m172,m171,m170,m169,m168,m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x18]
      simp (disch := decide) only [m177,m176,m175,m174,m173,m172,m171,m170,m169,m168,m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x19]
      simp (disch := decide) only [m177,m176,m175,m174,m173,m172,m171,m170,m169,m168,m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x20]
      simp (disch := decide) only [m177,m176,m175,m174,m173,m172,m171,m170,m169,m168,m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x21]
      simp (disch := decide) only [m177,m176,m175,m174,m173,m172,m171,m170,m169,m168,m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x22]
      simp (disch := decide) only [m177,m176,m175,m174,m173,m172,m171,m170,m169,m168,m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x23]
      simp (disch := decide) only [m177,m176,m175,m174,m173,m172,m171,m170,m169,m168,m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x24]
      simp (disch := decide) only [m177,m176,m175,m174,m173,m172,m171,m170,m169,m168,m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x25]
      simp (disch := decide) only [m177,m176,m175,m174,m173,m172,m171,m170,m169,m168,m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x26]
      simp (disch := decide) only [m177,m176,m175,m174,m173,m172,m171,m170,m169,m168,m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x27]
      simp (disch := decide) only [m177,m176,m175,m174,m173,m172,m171,m170,m169,m168,m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · contradiction

end Libp2p.QuicEmit.RISCV64
