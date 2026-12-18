import Proofs.OnOpenStreamRISCV64Ranges
noncomputable section
namespace Libp2p.OnOpenStream.RISCV64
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

variable {m n h : Machine}


theorem stepPrepare (e : Boundary c p s)  (l25 : Live c p s t 25) (mem : t.mem = (connected c p h).mem) (st : Delta p c.rest (spills c p s) t)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k10 : t.regs.get? .x10 = some (c.state)) :
    ∃ u, Segment c.base c.caller t (preparePath c) u ∧ Stable p s u ∧ allocateArgs c p h u := by
  let m25 := t
  have ex25 := Observed.RISCV64.execute_addi (prepared c.base 25 m25) _ (.Regidx 0) (.Regidx 13) 4 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 25 m25) = .ok 0#64 _ from rfl) (put13 _ _)
  let m26 := advanceRegister c.base 25 m25 .x13 (4#64)
  obtain ⟨h25,l26⟩ := l25.writeReg (j:=26) e .x13 (4#64) rfl (by decide) rfl ex25
  have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
  have ptr26 : m26.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m26,m25,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k10,BitVec.add_zero] <;> rfl
  have val26 : m26.regs.get? .x13 = some (4#64) := by
    simp (disch := decide) only [m26,m25,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k10,BitVec.add_zero] <;> rfl
  let m27 := storeAdvanced p c.base 26 m26 (c.frame+40) (4#64)
  have ok26 : c.writable (c.frame+40) := (.inl ⟨40,by decide,by decide,rfl⟩ : c.writable (c.frame+40))
  obtain ⟨h26,l27⟩ := l26.store (j:=27) (word:=4#64) (ptr:=c.frame) (a:=c.frame+40) e
    (.Regidx 13) (.Regidx 2) 40 rfl ok26 (alignWrite e ok26) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr26))
    (reg13 _ _ ((prepare_read (by decide)).trans val26)) rfl
  have r26 : Recorded c (event c.base 26 (some (c.frame+40,8))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr26]; rfl
  have st27 : Delta p c.rest (spills c p s) m27 := packet e (t:=m26) (st.same rfl) 40 (by decide) (by decide) (by decide) (4#64)
  have ptr27 : m27.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m27,m26,m25,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k10,BitVec.add_zero] <;> rfl
  have ok27 : c.readable (c.frame+24) 8 := ⟨rfl,.inl (.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24))⟩
  have read27 : loadWord p m27 (c.frame+24) = c.request := by
    exact keep24 e (t:=m27) (st27.same rfl)
  let m28 := advanceRegister c.base 27 m27 .x11 (c.request)
  obtain ⟨h27,l28⟩ := l27.load (j:=28) (ptr:=c.frame) (a:=c.frame+24) (word:=c.request) e
    (.Regidx 2) (.Regidx 11) 24 .x11 id rfl ok27 (alignRead e ok27) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr27))
    read27 put11 rfl (by decide) rfl
  have r27 : Recorded c (event c.base 27 (some (c.frame+24,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr27]; rfl
  have ptr28 : m28.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m28,m27,m26,m25,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k10,BitVec.add_zero] <;> rfl
  have ok28 : c.readable (c.request+32) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (rfl)))))⟩
  have read28 : loadWord p m28 (c.request+32) = word c.q.count := by
    exact (requestAt e (ownedChange e (t:=m28) (st27.same rfl)) 32 (by decide)).trans e.inputs.count
  let m29 := advanceRegister c.base 28 m28 .x15 (word c.q.count)
  obtain ⟨h28,l29⟩ := l28.load (j:=29) (ptr:=c.request) (a:=c.request+32) (word:=word c.q.count) e
    (.Regidx 11) (.Regidx 15) 32 .x15 id rfl ok28 (alignRead e ok28) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr28))
    read28 put15 rfl (by decide) rfl
  have r28 : Recorded c (event c.base 28 (some (c.request+32,8))) m28 m29 := by
    apply h28.recorded
    change event c.base 28 ((m28.regs.get? .x11).map (fun y => (y + (32#64),8))) = _
    rw [ptr28]; rfl
  have ptr29 : m29.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k10,BitVec.add_zero] <;> rfl
  have val29 : m29.regs.get? .x15 = some (word c.q.count) := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k10,BitVec.add_zero] <;> rfl
  let m30 := storeAdvanced p c.base 29 m29 (c.frame+64) (word c.q.count)
  have ok29 : c.writable (c.frame+64) := (.inl ⟨64,by decide,by decide,rfl⟩ : c.writable (c.frame+64))
  obtain ⟨h29,l30⟩ := l29.store (j:=30) (word:=word c.q.count) (ptr:=c.frame) (a:=c.frame+64) e
    (.Regidx 15) (.Regidx 2) 64 rfl ok29 (alignWrite e ok29) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr29))
    (reg15 _ _ ((prepare_read (by decide)).trans val29)) rfl
  have r29 : Recorded c (event c.base 29 (some (c.frame+64,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x2).map (fun y => (y + (64#64),8))) = _
    rw [ptr29]; rfl
  have ex30 := Observed.RISCV64.execute_addi (prepared c.base 30 m30) _ (.Regidx 0) (.Regidx 16) 136 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 30 m30) = .ok 0#64 _ from rfl) (put16 _ _)
  let m31 := advanceRegister c.base 30 m30 .x16 (136#64)
  obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x16 (136#64) rfl (by decide) rfl ex30
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  have lhs31 : m31.regs.get? .x15 = some (word c.q.count) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,m25,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k10,BitVec.add_zero] <;> rfl
  have rhs31 : m31.regs.get? .x16 = some (136#64) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,m25,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k10,BitVec.add_zero] <;> rfl
  have ex31 := ShellSize.RISCV64.execute_multiply (prepared c.base 31 m31) (.Regidx 15) (.Regidx 16) (.Regidx 15) _ _ _
    (reg15 _ _ ((prepare_read (by decide)).trans lhs31)) (reg16 _ _ ((prepare_read (by decide)).trans rhs31)) (put15 _ _)
  rw [show word c.q.count * 136#64 = word (bytes c.q) by simp [word,bytes,BitVec.ofNat_mul]] at ex31
  let m32 := advanceRegister c.base 31 m31 .x15 (word (bytes c.q))
  obtain ⟨h31,l32⟩ := l31.writeReg (j:=32) e .x15 (word (bytes c.q)) rfl (by decide) rfl ex31
  have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl
  have ptr32 : m32.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,m27,m26,m25,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k10,BitVec.add_zero] <;> rfl
  have val32 : m32.regs.get? .x15 = some (word (bytes c.q)) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,m27,m26,m25,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k10,BitVec.add_zero] <;> rfl
  let m33 := storeAdvanced p c.base 32 m32 (c.frame+80) (word (bytes c.q))
  have ok32 : c.writable (c.frame+80) := (.inl ⟨80,by decide,by decide,rfl⟩ : c.writable (c.frame+80))
  obtain ⟨h32,l33⟩ := l32.store (j:=33) (word:=word (bytes c.q)) (ptr:=c.frame) (a:=c.frame+80) e
    (.Regidx 15) (.Regidx 2) 80 rfl ok32 (alignWrite e ok32) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr32))
    (reg15 _ _ ((prepare_read (by decide)).trans val32)) rfl
  have r32 : Recorded c (event c.base 32 (some (c.frame+80,8))) m32 m33 := by
    apply h32.recorded
    change event c.base 32 ((m32.regs.get? .x2).map (fun y => (y + (80#64),8))) = _
    rw [ptr32]; rfl
  have src33 : m33.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,m28,m27,m26,m25,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k10,BitVec.add_zero] <;> rfl
  have ex33 := Observed.RISCV64.execute_addi (prepared c.base 33 m33) _ (.Regidx 2) (.Regidx 11) 80 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src33)) (put11 _ _)
  let m34 := advanceRegister c.base 33 m33 .x11 (c.frame+80)
  obtain ⟨h33,l34⟩ := l33.writeReg (j:=34) e .x11 (c.frame+80) rfl (by decide) rfl ex33
  have r33 : Recorded c (event c.base 33) m33 m34 := h33.recorded rfl
  have src34 : m34.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k10,BitVec.add_zero] <;> rfl
  have ex34 := Observed.RISCV64.execute_addi (prepared c.base 34 m34) _ (.Regidx 2) (.Regidx 12) 56 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src34)) (put12 _ _)
  let m35 := advanceRegister c.base 34 m34 .x12 (c.frame+56)
  obtain ⟨h34,l35⟩ := l34.writeReg (j:=35) e .x12 (c.frame+56) rfl (by decide) rfl ex34
  have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
  let m36 := enterAllocate c.base m35
  obtain ⟨h35,stable⟩ := transferAllocate e l35
  have r35 : Recorded c (event c.base 35) m35 m36 := h35.recorded rfl
  refine ⟨m36,r25 (r26 (r27 (r28 (r29 (r30 (r31 (r32 (r33 (r34 (r35 (.done _))))))))))),stable,⟨?_,?_,?_,?_,?_⟩,?_,(storeEq (storeEq (storeEq mem (c.frame+40) (4#64) p) (c.frame+64) (word c.q.count) p) (c.frame+80) (word (bytes c.q)) p)⟩
  · exact read_put _ _ _
  · unfold m36 enterAllocate
    rw [read_put_other _ _ _ _ (by decide),read_put,linkAllocate]
  · simp (disch := decide) only [m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k10,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k10,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k10,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k10,BitVec.add_zero] <;> rfl

end Libp2p.OnOpenStream.RISCV64
