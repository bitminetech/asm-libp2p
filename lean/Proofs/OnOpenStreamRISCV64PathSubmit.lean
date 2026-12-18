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


theorem stepSubmit (e : Boundary c p s) (sel : selected c.q)
    (connVal : loadWord p m (c.frame+48) = conn c.q)
    (listVal : loadWord p m (c.frame+56) = allocation c.q)
    (countVal : loadWord p m (c.frame+64) = word c.q.count) (l51 : Live c p s t 51) (mem : t.mem = m.mem) (st : Delta p c.rest (spills c p s) t)
    (k2 : t.regs.get? .x2 = some (c.frame)) :
    ∃ u, Segment c.base c.caller t (submitPath c) u ∧ Stable p s u ∧ attemptArgs c p m u := by
  let m51 := t
  have ptr51 : m51.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have ok51 : c.readable (c.frame+48) 8 := ⟨rfl,.inl (.inl ⟨48,by decide,by decide,rfl⟩ : c.writable (c.frame+48))⟩
  have read51 : loadWord p m51 (c.frame+48) = conn c.q := by
    rw [sameRead p (show m51.mem = (m).mem from mem)]
    exact connVal
  let m52 := advanceRegister c.base 51 m51 .x14 (conn c.q)
  obtain ⟨h51,l52⟩ := l51.load (j:=52) (ptr:=c.frame) (a:=c.frame+48) (word:=conn c.q) e
    (.Regidx 2) (.Regidx 14) 48 .x14 id rfl ok51 (alignRead e ok51) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr51))
    read51 put14 rfl (by decide) rfl
  have r51 : Recorded c (event c.base 51 (some (c.frame+48,8))) m51 m52 := by
    apply h51.recorded
    change event c.base 51 ((m51.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr51]; rfl
  have ptr52 : m52.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have val52 : m52.regs.get? .x14 = some (conn c.q) := by
    simp (disch := decide) only [m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  let m53 := storeAdvanced p c.base 52 m52 (c.frame+72) (conn c.q)
  have ok52 : c.writable (c.frame+72) := (.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72))
  obtain ⟨h52,l53⟩ := l52.store (j:=53) (word:=conn c.q) (ptr:=c.frame) (a:=c.frame+72) e
    (.Regidx 14) (.Regidx 2) 72 rfl ok52 (alignWrite e ok52) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr52))
    (reg14 _ _ ((prepare_read (by decide)).trans val52)) rfl
  have r52 : Recorded c (event c.base 52 (some (c.frame+72,8))) m52 m53 := by
    apply h52.recorded
    change event c.base 52 ((m52.regs.get? .x2).map (fun y => (y + (72#64),8))) = _
    rw [ptr52]; rfl
  have st53 : Delta p c.rest (spills c p s) m53 := packet e (t:=m52) (st.same rfl) 72 (by decide) (by decide) (by decide) (conn c.q)
  have ex53 := Observed.RISCV64.execute_addi (prepared c.base 53 m53) _ (.Regidx 0) (.Regidx 13) 3 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 53 m53) = .ok 0#64 _ from rfl) (put13 _ _)
  let m54 := advanceRegister c.base 53 m53 .x13 (3#64)
  obtain ⟨h53,l54⟩ := l53.writeReg (j:=54) e .x13 (3#64) rfl (by decide) rfl ex53
  have r53 : Recorded c (event c.base 53) m53 m54 := h53.recorded rfl
  have ptr54 : m54.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m54,m53,m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have val54 : m54.regs.get? .x13 = some (3#64) := by
    simp (disch := decide) only [m54,m53,m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  let m55 := storeAdvanced p c.base 54 m54 (c.frame+80) (3#64)
  have ok54 : c.writable (c.frame+80) := (.inl ⟨80,by decide,by decide,rfl⟩ : c.writable (c.frame+80))
  obtain ⟨h54,l55⟩ := l54.store (j:=55) (word:=3#64) (ptr:=c.frame) (a:=c.frame+80) e
    (.Regidx 13) (.Regidx 2) 80 rfl ok54 (alignWrite e ok54) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr54))
    (reg13 _ _ ((prepare_read (by decide)).trans val54)) rfl
  have r54 : Recorded c (event c.base 54 (some (c.frame+80,8))) m54 m55 := by
    apply h54.recorded
    change event c.base 54 ((m54.regs.get? .x2).map (fun y => (y + (80#64),8))) = _
    rw [ptr54]; rfl
  have st55 : Delta p c.rest (spills c p s) m55 := packet e (t:=m54) (st53.same rfl) 80 (by decide) (by decide) (by decide) (3#64)
  have ptr55 : m55.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m55,m54,m53,m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have ok55 : c.readable (c.frame+24) 8 := ⟨rfl,.inl (.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24))⟩
  have read55 : loadWord p m55 (c.frame+24) = c.request := by
    exact keep24 e (t:=m55) (st55.same rfl)
  let m56 := advanceRegister c.base 55 m55 .x11 (c.request)
  obtain ⟨h55,l56⟩ := l55.load (j:=56) (ptr:=c.frame) (a:=c.frame+24) (word:=c.request) e
    (.Regidx 2) (.Regidx 11) 24 .x11 id rfl ok55 (alignRead e ok55) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr55))
    read55 put11 rfl (by decide) rfl
  have r55 : Recorded c (event c.base 55 (some (c.frame+24,8))) m55 m56 := by
    apply h55.recorded
    change event c.base 55 ((m55.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr55]; rfl
  have ptr56 : m56.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m56,m55,m54,m53,m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have ok56 : c.readable (c.request+24) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inl rfl))))⟩
  have read56 : loadWord p m56 (c.request+24) = c.q.tag := by
    exact (requestAt e (ownedChange e (t:=m56) (st55.same rfl)) 24 (by decide)).trans e.inputs.tag
  let m57 := advanceRegister c.base 56 m56 .x13 (c.q.tag)
  obtain ⟨h56,l57⟩ := l56.load (j:=57) (ptr:=c.request) (a:=c.request+24) (word:=c.q.tag) e
    (.Regidx 11) (.Regidx 13) 24 .x13 id rfl ok56 (alignRead e ok56) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr56))
    read56 put13 rfl (by decide) rfl
  have r56 : Recorded c (event c.base 56 (some (c.request+24,8))) m56 m57 := by
    apply h56.recorded
    change event c.base 56 ((m56.regs.get? .x11).map (fun y => (y + (24#64),8))) = _
    rw [ptr56]; rfl
  have ptr57 : m57.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m57,m56,m55,m54,m53,m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have val57 : m57.regs.get? .x13 = some (c.q.tag) := by
    simp (disch := decide) only [m57,m56,m55,m54,m53,m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  let m58 := storeAdvanced p c.base 57 m57 (c.frame+88) (c.q.tag)
  have ok57 : c.writable (c.frame+88) := (.inl ⟨88,by decide,by decide,rfl⟩ : c.writable (c.frame+88))
  obtain ⟨h57,l58⟩ := l57.store (j:=58) (word:=c.q.tag) (ptr:=c.frame) (a:=c.frame+88) e
    (.Regidx 13) (.Regidx 2) 88 rfl ok57 (alignWrite e ok57) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr57))
    (reg13 _ _ ((prepare_read (by decide)).trans val57)) rfl
  have r57 : Recorded c (event c.base 57 (some (c.frame+88,8))) m57 m58 := by
    apply h57.recorded
    change event c.base 57 ((m57.regs.get? .x2).map (fun y => (y + (88#64),8))) = _
    rw [ptr57]; rfl
  have mem58 : m58.mem = ((storeWord p (storeWord p (storeWord p m (c.frame+72) (conn c.q)) (c.frame+80) (3#64)) (c.frame+88) (c.q.tag))).mem := (storeEq (storeEq (storeEq mem (c.frame+72) (conn c.q) p) (c.frame+80) (3#64) p) (c.frame+88) (c.q.tag) p)
  have ptr58 : m58.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m58,m57,m56,m55,m54,m53,m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have ok58 : c.readable (c.frame+56) 8 := ⟨rfl,.inl (.inl ⟨56,by decide,by decide,rfl⟩ : c.writable (c.frame+56))⟩
  have read58 : loadWord p m58 (c.frame+56) = allocation c.q := by
    have a := congrFun (sameRead p mem58) (c.frame+56)
    have a := a.trans (readLater e (storeWord p (storeWord p m (c.frame+72) (conn c.q)) (c.frame+80) (3#64)) 56 88 (by decide) (by decide) (.inl ⟨88,by decide,by decide,rfl⟩ : c.writable (c.frame+88)) (c.q.tag))
    have a := a.trans (readLater e (storeWord p m (c.frame+72) (conn c.q)) 56 80 (by decide) (by decide) (.inl ⟨80,by decide,by decide,rfl⟩ : c.writable (c.frame+80)) (3#64))
    have a := a.trans (readLater e m 56 72 (by decide) (by decide) (.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72)) (conn c.q))
    exact a.trans listVal
  let m59 := advanceRegister c.base 58 m58 .x14 (allocation c.q)
  obtain ⟨h58,l59⟩ := l58.load (j:=59) (ptr:=c.frame) (a:=c.frame+56) (word:=allocation c.q) e
    (.Regidx 2) (.Regidx 14) 56 .x14 id rfl ok58 (alignRead e ok58) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr58))
    read58 put14 rfl (by decide) rfl
  have r58 : Recorded c (event c.base 58 (some (c.frame+56,8))) m58 m59 := by
    apply h58.recorded
    change event c.base 58 ((m58.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [ptr58]; rfl
  have ptr59 : m59.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m59,m58,m57,m56,m55,m54,m53,m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have val59 : m59.regs.get? .x14 = some (allocation c.q) := by
    simp (disch := decide) only [m59,m58,m57,m56,m55,m54,m53,m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  let m60 := storeAdvanced p c.base 59 m59 (c.frame+96) (allocation c.q)
  have ok59 : c.writable (c.frame+96) := (.inl ⟨96,by decide,by decide,rfl⟩ : c.writable (c.frame+96))
  obtain ⟨h59,l60⟩ := l59.store (j:=60) (word:=allocation c.q) (ptr:=c.frame) (a:=c.frame+96) e
    (.Regidx 14) (.Regidx 2) 96 rfl ok59 (alignWrite e ok59) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr59))
    (reg14 _ _ ((prepare_read (by decide)).trans val59)) rfl
  have r59 : Recorded c (event c.base 59 (some (c.frame+96,8))) m59 m60 := by
    apply h59.recorded
    change event c.base 59 ((m59.regs.get? .x2).map (fun y => (y + (96#64),8))) = _
    rw [ptr59]; rfl
  have mem60 : m60.mem = ((storeWord p (storeWord p (storeWord p (storeWord p m (c.frame+72) (conn c.q)) (c.frame+80) (3#64)) (c.frame+88) (c.q.tag)) (c.frame+96) (allocation c.q))).mem := (storeEq (storeEq (storeEq (storeEq mem (c.frame+72) (conn c.q) p) (c.frame+80) (3#64) p) (c.frame+88) (c.q.tag) p) (c.frame+96) (allocation c.q) p)
  have ptr60 : m60.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m60,m59,m58,m57,m56,m55,m54,m53,m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have ok60 : c.readable (c.frame+64) 8 := ⟨rfl,.inl (.inl ⟨64,by decide,by decide,rfl⟩ : c.writable (c.frame+64))⟩
  have read60 : loadWord p m60 (c.frame+64) = word c.q.count := by
    have a := congrFun (sameRead p mem60) (c.frame+64)
    have a := a.trans (readLater e (storeWord p (storeWord p (storeWord p m (c.frame+72) (conn c.q)) (c.frame+80) (3#64)) (c.frame+88) (c.q.tag)) 64 96 (by decide) (by decide) (.inl ⟨96,by decide,by decide,rfl⟩ : c.writable (c.frame+96)) (allocation c.q))
    have a := a.trans (readLater e (storeWord p (storeWord p m (c.frame+72) (conn c.q)) (c.frame+80) (3#64)) 64 88 (by decide) (by decide) (.inl ⟨88,by decide,by decide,rfl⟩ : c.writable (c.frame+88)) (c.q.tag))
    have a := a.trans (readLater e (storeWord p m (c.frame+72) (conn c.q)) 64 80 (by decide) (by decide) (.inl ⟨80,by decide,by decide,rfl⟩ : c.writable (c.frame+80)) (3#64))
    have a := a.trans (readLater e m 64 72 (by decide) (by decide) (.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72)) (conn c.q))
    exact a.trans countVal
  let m61 := advanceRegister c.base 60 m60 .x14 (word c.q.count)
  obtain ⟨h60,l61⟩ := l60.load (j:=61) (ptr:=c.frame) (a:=c.frame+64) (word:=word c.q.count) e
    (.Regidx 2) (.Regidx 14) 64 .x14 id rfl ok60 (alignRead e ok60) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr60))
    read60 put14 rfl (by decide) rfl
  have r60 : Recorded c (event c.base 60 (some (c.frame+64,8))) m60 m61 := by
    apply h60.recorded
    change event c.base 60 ((m60.regs.get? .x2).map (fun y => (y + (64#64),8))) = _
    rw [ptr60]; rfl
  have ptr61 : m61.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,m56,m55,m54,m53,m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have val61 : m61.regs.get? .x14 = some (word c.q.count) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,m56,m55,m54,m53,m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  let m62 := storeAdvanced p c.base 61 m61 (c.frame+104) (word c.q.count)
  have ok61 : c.writable (c.frame+104) := (.inl ⟨104,by decide,by decide,rfl⟩ : c.writable (c.frame+104))
  obtain ⟨h61,l62⟩ := l61.store (j:=62) (word:=word c.q.count) (ptr:=c.frame) (a:=c.frame+104) e
    (.Regidx 14) (.Regidx 2) 104 rfl ok61 (alignWrite e ok61) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr61))
    (reg14 _ _ ((prepare_read (by decide)).trans val61)) rfl
  have r61 : Recorded c (event c.base 61 (some (c.frame+104,8))) m61 m62 := by
    apply h61.recorded
    change event c.base 61 ((m61.regs.get? .x2).map (fun y => (y + (104#64),8))) = _
    rw [ptr61]; rfl
  have packed : m62.mem = (pack c p c.q.stream m).mem := by
    obtain ⟨_,tg,tag,list,cnt⟩ := e.valid.app sel
    unfold pack
    rw [tg,tag,list,cnt]
    exact (storeEq (storeEq (storeEq (storeEq (storeEq mem (c.frame+72) (conn c.q) p) (c.frame+80) (3#64) p) (c.frame+88) (c.q.tag) p) (c.frame+96) (allocation c.q) p) (c.frame+104) (word c.q.count) p)
  have d0 := st.same (u:=m) mem.symm
  have d0 := packet e d0 72 (by decide) (by decide) (by decide) (conn c.q)
  have d0 := packet e d0 80 (by decide) (by decide) (by decide) (3#64)
  have d0 := packet e d0 88 (by decide) (by decide) (by decide) (c.q.tag)
  have d0 := packet e d0 96 (by decide) (by decide) (by decide) (allocation c.q)
  have d0 := packet e d0 104 (by decide) (by decide) (by decide) (word c.q.count)
  have d62 : Delta p c.rest (spills c p s) m62 := d0.same (storeEq (storeEq (storeEq (storeEq (storeEq mem (c.frame+72) (conn c.q) p) (c.frame+80) (3#64) p) (c.frame+88) (c.q.tag) p) (c.frame+96) (allocation c.q) p) (c.frame+104) (word c.q.count) p)
  have ptr62 : m62.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have ok62 : c.readable (c.frame+16) 8 := ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  have read62 : loadWord p m62 (c.frame+16) = c.state := by
    exact keep16 e (t:=m62) (d62.same rfl)
  let m63 := advanceRegister c.base 62 m62 .x10 (c.state)
  obtain ⟨h62,l63⟩ := l62.load (j:=63) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok62 (alignRead e ok62) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr62))
    read62 put10 rfl (by decide) rfl
  have r62 : Recorded c (event c.base 62 (some (c.frame+16,8))) m62 m63 := by
    apply h62.recorded
    change event c.base 62 ((m62.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr62]; rfl
  have src63 : m63.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have ex63 := Observed.RISCV64.execute_addi (prepared c.base 63 m63) _ (.Regidx 2) (.Regidx 11) 72 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src63)) (put11 _ _)
  let m64 := advanceRegister c.base 63 m63 .x11 (c.frame+72)
  obtain ⟨h63,l64⟩ := l63.writeReg (j:=64) e .x11 (c.frame+72) rfl (by decide) rfl ex63
  have r63 : Recorded c (event c.base 63) m63 m64 := h63.recorded rfl
  have src64 : m64.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have ex64 := Observed.RISCV64.execute_addi (prepared c.base 64 m64) _ (.Regidx 2) (.Regidx 12) 112 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src64)) (put12 _ _)
  let m65 := advanceRegister c.base 64 m64 .x12 (c.frame+112)
  obtain ⟨h64,l65⟩ := l64.writeReg (j:=65) e .x12 (c.frame+112) rfl (by decide) rfl ex64
  have r64 : Recorded c (event c.base 64) m64 m65 := h64.recorded rfl
  let m66 := enterAttempt c.base m65
  obtain ⟨h65,stable⟩ := transferAttempt e l65
  have r65 : Recorded c (event c.base 65) m65 m66 := h65.recorded rfl
  refine ⟨m66,r51 (r52 (r53 (r54 (r55 (r56 (r57 (r58 (r59 (r60 (r61 (r62 (r63 (r64 (r65 (.done _))))))))))))))),stable,⟨?_,?_,?_,?_,?_⟩,?_,packed⟩
  · exact read_put _ _ _
  · unfold m66 enterAttempt
    rw [read_put_other _ _ _ _ (by decide),read_put,linkAttempt]
  · simp (disch := decide) only [m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl

end Libp2p.OnOpenStream.RISCV64
