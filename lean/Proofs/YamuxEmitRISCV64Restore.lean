import Proofs.YamuxEmitRISCV64Branch
import Proofs.YamuxEmitRISCV64Link
import Proofs.YamuxEmitRISCV64Words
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
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open SeenFind (AtByte)
variable {m n : Machine} {rs : List Record} {z : Spot}

def ending (c : Call) (g : Cursor) :=
  ([321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336] : List (Fin 337)).map
    (observation c.base c.state c.frame c.request c.actions c.receipt c.q g)

theorem restore (e : Boundary c p s) (g : Cursor) (f : Frame c p s t)
    (l321 : Live c p s t 321) (sp : t.regs.get? .x2 = some c.frame) :
    ∃ u, Segment c.base c.caller t (ending c g) u ∧ Final c p s u ∧ u.mem = t.mem := by
  let m321 := t
  have ex321 := Observed.RISCV64.execute_addi (prepared c.base 321 m321) _ (.Regidx 0) (.Regidx 10) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 321 m321) = .ok 0#64 _ from rfl) (put10 _ _)
  let m322 := advanceRegister c.base 321 m321 .x10 (0#64)
  obtain ⟨h321,l322⟩ := l321.writeReg (j:=322) e .x10 (0#64) rfl (by decide) rfl ex321
  have r321 : Recorded c (event c.base 321) m321 m322 := h321.recorded rfl
  have ptr322 : m322.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok322 : c.readable (c.frame) 8 := .inl ⟨rfl,.inl (.inl ⟨0,by decide,by decide,by simp [word]⟩)⟩
  have read322 : loadWord p m322 (c.frame) = c.caller := by
    exact Option.some.inj (f.stack.x1.symm.trans e.returnPtr)
  let m323 := advanceRegister c.base 322 m322 .x1 (c.caller)
  obtain ⟨h322,l323⟩ := l322.load (j:=323) (ptr:=c.frame) (a:=c.frame) (word:=c.caller) e
    (.Regidx 2) (.Regidx 1) 0 .x1 id rfl ok322 (alignRead e ok322) (BitVec.add_zero _)
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr322))
    read322 write_x1 rfl (by decide) rfl
  have r322 : Recorded c (event c.base 322 (some (c.frame,8))) m322 m323 := by
    apply h322.recorded
    change event c.base 322 ((m322.regs.get? .x2).map (fun y => (y + (0#64),8))) = _
    rw [ptr322]; simp
  have ptr323 : m323.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok323 : c.readable (c.frame+8) 8 := .inl ⟨rfl,.inl (.inl ⟨8,by decide,by decide,rfl⟩)⟩
  have read323 : loadWord p m323 (c.frame+8) = loadWord p t (c.frame+8) := by
    rfl
  let m324 := advanceRegister c.base 323 m323 .x8 (loadWord p t (c.frame+8))
  obtain ⟨h323,l324⟩ := l323.load (j:=324) (ptr:=c.frame) (a:=c.frame+8) (word:=loadWord p t (c.frame+8)) e
    (.Regidx 2) (.Regidx 8) 8 .x8 id rfl ok323 (alignRead e ok323) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr323))
    read323 put8 rfl (by decide) rfl
  have r323 : Recorded c (event c.base 323 (some (c.frame+8,8))) m323 m324 := by
    apply h323.recorded
    change event c.base 323 ((m323.regs.get? .x2).map (fun y => (y + (8#64),8))) = _
    rw [ptr323]; rfl
  have ptr324 : m324.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok324 : c.readable (c.frame+16) 8 := .inl ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩)⟩
  have read324 : loadWord p m324 (c.frame+16) = loadWord p t (c.frame+16) := by
    rfl
  let m325 := advanceRegister c.base 324 m324 .x9 (loadWord p t (c.frame+16))
  obtain ⟨h324,l325⟩ := l324.load (j:=325) (ptr:=c.frame) (a:=c.frame+16) (word:=loadWord p t (c.frame+16)) e
    (.Regidx 2) (.Regidx 9) 16 .x9 id rfl ok324 (alignRead e ok324) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr324))
    read324 put9 rfl (by decide) rfl
  have r324 : Recorded c (event c.base 324 (some (c.frame+16,8))) m324 m325 := by
    apply h324.recorded
    change event c.base 324 ((m324.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr324]; rfl
  have ptr325 : m325.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m325,m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok325 : c.readable (c.frame+24) 8 := .inl ⟨rfl,.inl (.inl ⟨24,by decide,by decide,rfl⟩)⟩
  have read325 : loadWord p m325 (c.frame+24) = loadWord p t (c.frame+24) := by
    rfl
  let m326 := advanceRegister c.base 325 m325 .x18 (loadWord p t (c.frame+24))
  obtain ⟨h325,l326⟩ := l325.load (j:=326) (ptr:=c.frame) (a:=c.frame+24) (word:=loadWord p t (c.frame+24)) e
    (.Regidx 2) (.Regidx 18) 24 .x18 id rfl ok325 (alignRead e ok325) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr325))
    read325 put18 rfl (by decide) rfl
  have r325 : Recorded c (event c.base 325 (some (c.frame+24,8))) m325 m326 := by
    apply h325.recorded
    change event c.base 325 ((m325.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr325]; rfl
  have ptr326 : m326.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m326,m325,m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok326 : c.readable (c.frame+32) 8 := .inl ⟨rfl,.inl (.inl ⟨32,by decide,by decide,rfl⟩)⟩
  have read326 : loadWord p m326 (c.frame+32) = loadWord p t (c.frame+32) := by
    rfl
  let m327 := advanceRegister c.base 326 m326 .x19 (loadWord p t (c.frame+32))
  obtain ⟨h326,l327⟩ := l326.load (j:=327) (ptr:=c.frame) (a:=c.frame+32) (word:=loadWord p t (c.frame+32)) e
    (.Regidx 2) (.Regidx 19) 32 .x19 id rfl ok326 (alignRead e ok326) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr326))
    read326 put19 rfl (by decide) rfl
  have r326 : Recorded c (event c.base 326 (some (c.frame+32,8))) m326 m327 := by
    apply h326.recorded
    change event c.base 326 ((m326.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr326]; rfl
  have ptr327 : m327.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m327,m326,m325,m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok327 : c.readable (c.frame+40) 8 := .inl ⟨rfl,.inl (.inl ⟨40,by decide,by decide,rfl⟩)⟩
  have read327 : loadWord p m327 (c.frame+40) = loadWord p t (c.frame+40) := by
    rfl
  let m328 := advanceRegister c.base 327 m327 .x20 (loadWord p t (c.frame+40))
  obtain ⟨h327,l328⟩ := l327.load (j:=328) (ptr:=c.frame) (a:=c.frame+40) (word:=loadWord p t (c.frame+40)) e
    (.Regidx 2) (.Regidx 20) 40 .x20 id rfl ok327 (alignRead e ok327) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr327))
    read327 put20 rfl (by decide) rfl
  have r327 : Recorded c (event c.base 327 (some (c.frame+40,8))) m327 m328 := by
    apply h327.recorded
    change event c.base 327 ((m327.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr327]; rfl
  have ptr328 : m328.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m328,m327,m326,m325,m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok328 : c.readable (c.frame+48) 8 := .inl ⟨rfl,.inl (.inl ⟨48,by decide,by decide,rfl⟩)⟩
  have read328 : loadWord p m328 (c.frame+48) = loadWord p t (c.frame+48) := by
    rfl
  let m329 := advanceRegister c.base 328 m328 .x21 (loadWord p t (c.frame+48))
  obtain ⟨h328,l329⟩ := l328.load (j:=329) (ptr:=c.frame) (a:=c.frame+48) (word:=loadWord p t (c.frame+48)) e
    (.Regidx 2) (.Regidx 21) 48 .x21 id rfl ok328 (alignRead e ok328) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr328))
    read328 put21 rfl (by decide) rfl
  have r328 : Recorded c (event c.base 328 (some (c.frame+48,8))) m328 m329 := by
    apply h328.recorded
    change event c.base 328 ((m328.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr328]; rfl
  have ptr329 : m329.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m329,m328,m327,m326,m325,m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok329 : c.readable (c.frame+56) 8 := .inl ⟨rfl,.inl (.inl ⟨56,by decide,by decide,rfl⟩)⟩
  have read329 : loadWord p m329 (c.frame+56) = loadWord p t (c.frame+56) := by
    rfl
  let m330 := advanceRegister c.base 329 m329 .x22 (loadWord p t (c.frame+56))
  obtain ⟨h329,l330⟩ := l329.load (j:=330) (ptr:=c.frame) (a:=c.frame+56) (word:=loadWord p t (c.frame+56)) e
    (.Regidx 2) (.Regidx 22) 56 .x22 id rfl ok329 (alignRead e ok329) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr329))
    read329 put22 rfl (by decide) rfl
  have r329 : Recorded c (event c.base 329 (some (c.frame+56,8))) m329 m330 := by
    apply h329.recorded
    change event c.base 329 ((m329.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [ptr329]; rfl
  have ptr330 : m330.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m330,m329,m328,m327,m326,m325,m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok330 : c.readable (c.frame+64) 8 := .inl ⟨rfl,.inl (.inl ⟨64,by decide,by decide,rfl⟩)⟩
  have read330 : loadWord p m330 (c.frame+64) = loadWord p t (c.frame+64) := by
    rfl
  let m331 := advanceRegister c.base 330 m330 .x23 (loadWord p t (c.frame+64))
  obtain ⟨h330,l331⟩ := l330.load (j:=331) (ptr:=c.frame) (a:=c.frame+64) (word:=loadWord p t (c.frame+64)) e
    (.Regidx 2) (.Regidx 23) 64 .x23 id rfl ok330 (alignRead e ok330) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr330))
    read330 put23 rfl (by decide) rfl
  have r330 : Recorded c (event c.base 330 (some (c.frame+64,8))) m330 m331 := by
    apply h330.recorded
    change event c.base 330 ((m330.regs.get? .x2).map (fun y => (y + (64#64),8))) = _
    rw [ptr330]; rfl
  have ptr331 : m331.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m331,m330,m329,m328,m327,m326,m325,m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok331 : c.readable (c.frame+72) 8 := .inl ⟨rfl,.inl (.inl ⟨72,by decide,by decide,rfl⟩)⟩
  have read331 : loadWord p m331 (c.frame+72) = loadWord p t (c.frame+72) := by
    rfl
  let m332 := advanceRegister c.base 331 m331 .x24 (loadWord p t (c.frame+72))
  obtain ⟨h331,l332⟩ := l331.load (j:=332) (ptr:=c.frame) (a:=c.frame+72) (word:=loadWord p t (c.frame+72)) e
    (.Regidx 2) (.Regidx 24) 72 .x24 id rfl ok331 (alignRead e ok331) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr331))
    read331 put24 rfl (by decide) rfl
  have r331 : Recorded c (event c.base 331 (some (c.frame+72,8))) m331 m332 := by
    apply h331.recorded
    change event c.base 331 ((m331.regs.get? .x2).map (fun y => (y + (72#64),8))) = _
    rw [ptr331]; rfl
  have ptr332 : m332.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m332,m331,m330,m329,m328,m327,m326,m325,m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok332 : c.readable (c.frame+80) 8 := .inl ⟨rfl,.inl (.inl ⟨80,by decide,by decide,rfl⟩)⟩
  have read332 : loadWord p m332 (c.frame+80) = loadWord p t (c.frame+80) := by
    rfl
  let m333 := advanceRegister c.base 332 m332 .x25 (loadWord p t (c.frame+80))
  obtain ⟨h332,l333⟩ := l332.load (j:=333) (ptr:=c.frame) (a:=c.frame+80) (word:=loadWord p t (c.frame+80)) e
    (.Regidx 2) (.Regidx 25) 80 .x25 id rfl ok332 (alignRead e ok332) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr332))
    read332 put25 rfl (by decide) rfl
  have r332 : Recorded c (event c.base 332 (some (c.frame+80,8))) m332 m333 := by
    apply h332.recorded
    change event c.base 332 ((m332.regs.get? .x2).map (fun y => (y + (80#64),8))) = _
    rw [ptr332]; rfl
  have ptr333 : m333.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m333,m332,m331,m330,m329,m328,m327,m326,m325,m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok333 : c.readable (c.frame+88) 8 := .inl ⟨rfl,.inl (.inl ⟨88,by decide,by decide,rfl⟩)⟩
  have read333 : loadWord p m333 (c.frame+88) = loadWord p t (c.frame+88) := by
    rfl
  let m334 := advanceRegister c.base 333 m333 .x26 (loadWord p t (c.frame+88))
  obtain ⟨h333,l334⟩ := l333.load (j:=334) (ptr:=c.frame) (a:=c.frame+88) (word:=loadWord p t (c.frame+88)) e
    (.Regidx 2) (.Regidx 26) 88 .x26 id rfl ok333 (alignRead e ok333) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr333))
    read333 put26 rfl (by decide) rfl
  have r333 : Recorded c (event c.base 333 (some (c.frame+88,8))) m333 m334 := by
    apply h333.recorded
    change event c.base 333 ((m333.regs.get? .x2).map (fun y => (y + (88#64),8))) = _
    rw [ptr333]; rfl
  have ptr334 : m334.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m334,m333,m332,m331,m330,m329,m328,m327,m326,m325,m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have ok334 : c.readable (c.frame+96) 8 := .inl ⟨rfl,.inl (.inl ⟨96,by decide,by decide,rfl⟩)⟩
  have read334 : loadWord p m334 (c.frame+96) = loadWord p t (c.frame+96) := by
    rfl
  let m335 := advanceRegister c.base 334 m334 .x27 (loadWord p t (c.frame+96))
  obtain ⟨h334,l335⟩ := l334.load (j:=335) (ptr:=c.frame) (a:=c.frame+96) (word:=loadWord p t (c.frame+96)) e
    (.Regidx 2) (.Regidx 27) 96 .x27 id rfl ok334 (alignRead e ok334) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr334))
    read334 put27 rfl (by decide) rfl
  have r334 : Recorded c (event c.base 334 (some (c.frame+96,8))) m334 m335 := by
    apply h334.recorded
    change event c.base 334 ((m334.regs.get? .x2).map (fun y => (y + (96#64),8))) = _
    rw [ptr334]; rfl
  have stack : m335.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m335,m334,m333,m332,m331,m330,m329,m328,m327,m326,m325,m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have effect := execute_stack_adjust (prepared c.base 335 m335) c.frame 176#12
    (by rw [prepare_read (by decide)]; exact stack)
  have pop : c.frame + (176#12).signExtend 64 = c.stack := BitVec.sub_add_cancel _ _
  rw [pop] at effect
  let m336 := advanceRegister c.base 335 m335 .x2 c.stack
  obtain ⟨h335,l336⟩ := l335.writeReg (j := 336) e .x2 c.stack rfl (by decide) rfl effect
  have r335 : Recorded c (event c.base 335) m335 m336 := h335.recorded rfl
  have ra : m336.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m336,m335,m334,m333,m332,m331,m330,m329,m328,m327,m326,m325,m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  have prep : Stable p s (prepared c.base 336 m336) := l336.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 336 m336) c.caller (sequentialTarget c.base 336)
    (by rw [prepare_read (by decide)]; exact ra) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  let post := returns c.base c.caller m336
  have r336 : Recorded c (event c.base 336) m336 post :=
    InstructionEdge.recorded (l336.step e ret (read_put _ _ _)) rfl
  have kept (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      post.regs.get? r = m336.regs.get? r := by
    rw [show post = returns c.base c.caller m336 from rfl,returns,read_put_other _ _ _ _ pc,
      read_put_other _ _ _ _ next,prepare_read next]
  have seg : Segment c.base c.caller t (ending c g) post :=
    r321 (r322 (r323 (r324 (r325 (r326 (r327 (r328 (r329 (r330 (r331 (r332 (r333 (r334 (r335 (r336 (.done _))))))))))))))))
  refine ⟨post,seg,⟨?_,⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,
    (kept .x1 (by decide) (by decide)).trans ra,?_⟩,f.delta.same rfl⟩,rfl⟩
  · rw [kept _ (by decide) (by decide)]
    simp (disch := decide) only [m336,m335,m334,m333,m332,m331,m330,m329,m328,m327,m326,m325,m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  · rw [kept _ (by decide) (by decide)]
    simp (disch := decide) only [m336,m335,m334,m333,m332,m331,m330,m329,m328,m327,m326,m325,m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
  · intro r h
    unfold saved at h
    split at h
    · rw [kept _ (by decide) (by decide),f.stack.x8]
      simp (disch := decide) only [m336,m335,m334,m333,m332,m331,m330,m329,m328,m327,m326,m325,m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x9]
      simp (disch := decide) only [m336,m335,m334,m333,m332,m331,m330,m329,m328,m327,m326,m325,m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x18]
      simp (disch := decide) only [m336,m335,m334,m333,m332,m331,m330,m329,m328,m327,m326,m325,m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x19]
      simp (disch := decide) only [m336,m335,m334,m333,m332,m331,m330,m329,m328,m327,m326,m325,m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x20]
      simp (disch := decide) only [m336,m335,m334,m333,m332,m331,m330,m329,m328,m327,m326,m325,m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x21]
      simp (disch := decide) only [m336,m335,m334,m333,m332,m331,m330,m329,m328,m327,m326,m325,m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x22]
      simp (disch := decide) only [m336,m335,m334,m333,m332,m331,m330,m329,m328,m327,m326,m325,m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x23]
      simp (disch := decide) only [m336,m335,m334,m333,m332,m331,m330,m329,m328,m327,m326,m325,m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x24]
      simp (disch := decide) only [m336,m335,m334,m333,m332,m331,m330,m329,m328,m327,m326,m325,m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x25]
      simp (disch := decide) only [m336,m335,m334,m333,m332,m331,m330,m329,m328,m327,m326,m325,m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x26]
      simp (disch := decide) only [m336,m335,m334,m333,m332,m331,m330,m329,m328,m327,m326,m325,m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · rw [kept _ (by decide) (by decide),f.stack.x27]
      simp (disch := decide) only [m336,m335,m334,m333,m332,m331,m330,m329,m328,m327,m326,m325,m324,m323,m322,m321,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp] <;> rfl
    · contradiction

end Libp2p.YamuxEmit.RISCV64
