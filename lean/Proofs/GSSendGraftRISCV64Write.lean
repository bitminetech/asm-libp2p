import Proofs.GSSendGraftRISCV64Read
noncomputable section
namespace Libp2p.GSSendGraft.RISCV64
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



open MsPut.RISCV64 (writeByte byte_congr)
theorem prepareRun (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    (h : Ready c p s t 24 (allocated c p s))
    (arg : t.regs.get? .x11 = some c.input) (off : t.regs.get? .x12 = some (place c.q))
    (fit : c.payload c.origin) :
    ∃ u, Segment c.base c.caller t (prepareWrite c c.origin) u ∧
      Writing c p s u 31 (c.origin+1) (inner c.q) (writeByte p (allocated c p s) c.origin 26) := by
  let m24 := t
  obtain ⟨l24,sp,mem⟩ := h
  have rd24 : loadWord p m24 (c.frame+8) = c.state := by
    rw [sameRead p mem]; exact (pointers e z).1
  have p24 : m24.regs.get? .x2 = some (c.frame) := sp
  have ok24 : c.readable (c.frame+8) 8 := ⟨rfl,.inl (.inl (.inr (.inl rfl)))⟩
  let m25 := advanceRegister c.base 24 m24 .x13 (c.state)
  obtain ⟨h24,l25⟩ := l24.load (j:=25) (ptr:=c.frame) (a:=c.frame+8) (word:=c.state) e
    (.Regidx 2) (.Regidx 13) 8 .x13 id rfl ok24 (alignRead e ok24) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p24)) rd24 put13 rfl (by decide) rfl
  have r24 : Recorded c (event c.base 24 (some (c.frame+8,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x2).map (fun x => (x + (8#64),8))) = _
    rw [p24]; rfl
  have v25 : m25.regs.get? .x13 = some (c.state) := advance_known _ _ _ _ _ (by decide)
  have offset : m25.regs.get? .x12 = some (place c.q) := by
    simp (disch := decide) only [m25,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m24,off]
  have add25 := Observed.RISCV64.execute_add (prepared c.base 25 m25) _
    (.Regidx 12) (.Regidx 13) (.Regidx 12) (c.state) (place c.q)
    (reg13 _ _ ((prepare_read (by decide)).trans v25))
    (reg12 _ _ ((prepare_read (by decide)).trans offset)) (put12 _ _)
  let m26 := advanceRegister c.base 25 m25 .x12 (c.origin)
  obtain ⟨h25,l26⟩ := l25.writeReg (j:=26) e .x12 (c.origin) rfl (by decide) rfl add25
  have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
  have add26 := Observed.RISCV64.execute_addi (prepared c.base 26 m26) _
    (.Regidx 0) (.Regidx 14) (26) (0) rfl (put14 _ _)
  let m27 := advanceRegister c.base 26 m26 .x14 (26)
  obtain ⟨h26,l27⟩ := l26.writeReg (j:=27) e .x14 (26) rfl (by decide) rfl add26
  have r26 : Recorded c (event c.base 26) m26 m27 := h26.recorded rfl
  have ptr27 : m27.regs.get? .x12 = some (c.origin) := by
    simp (disch := decide) only [m27,m26,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have src27 : m27.regs.get? .x14 = some (26) := advance_known _ _ _ _ _ (by decide)
  let m28 := stored c p 27 m27 c.origin (26)
  obtain ⟨h27,l28⟩ := byteWrite e (j:=28) (v:=26) l27 fit ptr27 (.Regidx 14)
    (reg14 _ _ ((prepare_read (by decide)).trans src27)) rfl rfl nz
  have r27 : Recorded c (event c.base 27 (some (c.origin,1))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr27];simp
  have v28 : m28.regs.get? .x12 = some (c.origin) := by
    simp (disch := decide) only [m28,m27,m26,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have add28 := Observed.RISCV64.execute_addi (prepared c.base 28 m28) _
    (.Regidx 12) (.Regidx 12) (1) (c.origin) (reg12 _ _ ((prepare_read (by decide)).trans v28)) (put12 _ _)
  let m29 := advanceRegister c.base 28 m28 .x12 (c.origin+1)
  obtain ⟨h28,l29⟩ := l28.writeReg (j:=29) e .x12 (c.origin+1) rfl (by decide) rfl add28
  have r28 : Recorded c (event c.base 28) m28 m29 := h28.recorded rfl
  have d : Delta p c.payload (allocated c p s) m29 :=
    ((Delta.refl p c.payload (allocated c p s)).byte fit 26).same (byte_congr (p:=p) (a:=c.origin) (v:=26) mem)
  have rd29 := readLength e z nz d
  have p29 : m29.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m24,arg]
  have ok29 : c.readable (c.input+56) 8 := ⟨rfl,.inl (w56 c)⟩
  let m30 := advanceRegister c.base 29 m29 .x14 (inner c.q)
  obtain ⟨h29,l30⟩ := l29.load (j:=30) (ptr:=c.input) (a:=c.input+56) (word:=inner c.q) e
    (.Regidx 11) (.Regidx 14) 56 .x14 id rfl ok29 (alignRead e ok29) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p29)) rd29 put14 rfl (by decide) rfl
  have r29 : Recorded c (event c.base 29 (some (c.input+56,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x11).map (fun x => (x + (56#64),8))) = _
    rw [p29]; rfl
  have add30 := Observed.RISCV64.execute_addi (prepared c.base 30 m30) _
    (.Regidx 0) (.Regidx 16) (128) (0) rfl (put16 _ _)
  let m31 := advanceRegister c.base 30 m30 .x16 (128)
  obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x16 (128) rfl (by decide) rfl add30
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  refine ⟨m31,r24 ( r25 ( r26 ( r27 ( r28 ( r29 ( r30 ( .done _))))))),⟨l31,?_, ?_, ?_, ?_, ?_, ?_, byte_congr (a:=c.origin) (p:=p) (v:=26) mem⟩⟩
  all_goals simp (disch := decide) only [m31,m30,m29,m28,m27,m26,m25,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m24,sp,arg]

theorem keyRun (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    {m : Machine} {a v : Word} (h : Writing c p s t 39 a v m)
    (delta : Delta p c.payload (allocated c p s) m) (fit : c.payload a) :
    ∃ u, Segment c.base c.caller t (writeKey c a) u ∧
      Writing c p s u 45 (a+1) (count c.q) (writeByte p m a 10) := by
  let m39 := t
  obtain ⟨l39,sp,arg,xreg,state,value,limit,mem⟩ := h
  have add39 := Observed.RISCV64.execute_addi (prepared c.base 39 m39) _
    (.Regidx 0) (.Regidx 14) (10) (0) rfl (put14 _ _)
  let m40 := advanceRegister c.base 39 m39 .x14 (10)
  obtain ⟨h39,l40⟩ := l39.writeReg (j:=40) e .x14 (10) rfl (by decide) rfl add39
  have r39 : Recorded c (event c.base 39) m39 m40 := h39.recorded rfl
  have ptr40 : m40.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m40,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m39,xreg]
  have src40 : m40.regs.get? .x14 = some (10) := advance_known _ _ _ _ _ (by decide)
  let m41 := stored c p 40 m40 a (10)
  obtain ⟨h40,l41⟩ := byteWrite e (j:=41) (v:=10) l40 fit ptr40 (.Regidx 14)
    (reg14 _ _ ((prepare_read (by decide)).trans src40)) rfl rfl nz
  have r40 : Recorded c (event c.base 40 (some (a,1))) m40 m41 := by
    apply h40.recorded
    change event c.base 40 ((m40.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr40];simp
  have v41 : m41.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m41,m40,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m39,xreg]
  have add41 := Observed.RISCV64.execute_addi (prepared c.base 41 m41) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v41)) (put12 _ _)
  let m42 := advanceRegister c.base 41 m41 .x12 (a+1)
  obtain ⟨h41,l42⟩ := l41.writeReg (j:=42) e .x12 (a+1) rfl (by decide) rfl add41
  have r41 : Recorded c (event c.base 41) m41 m42 := h41.recorded rfl
  have d := delta.byte fit 10
  have same : m42.mem = (writeByte p m a 10).mem := byte_congr (a:=a) (p:=p) (v:=10) mem
  have rd42 : loadWord p m42 (c.input+48) = c.q.topic :=
    readTopic e z nz (d.same same)
  have p42 : m42.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m42,m41,m40,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m39,arg]
  have ok42 : c.readable (c.input+48) 8 := ⟨rfl,(.inr (.inr rfl))⟩
  let m43 := advanceRegister c.base 42 m42 .x14 (c.q.topic)
  obtain ⟨h42,l43⟩ := l42.load (j:=43) (ptr:=c.input) (a:=c.input+48) (word:=c.q.topic) e
    (.Regidx 11) (.Regidx 14) 48 .x14 id rfl ok42 (alignRead e ok42) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p42)) rd42 put14 rfl (by decide) rfl
  have r42 : Recorded c (event c.base 42 (some (c.input+48,8))) m42 m43 := by
    apply h42.recorded
    change event c.base 42 ((m42.regs.get? .x11).map (fun x => (x + (48#64),8))) = _
    rw [p42]; rfl
  have v43 : m43.regs.get? .x13 = some (c.state) := by
    simp (disch := decide) only [m43,m42,m41,m40,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m39,state]
  have off : m43.regs.get? .x14 = some (c.q.topic) := advance_known _ _ _ _ _ (by decide)
  have add43 := Observed.RISCV64.execute_add (prepared c.base 43 m43) _
    (.Regidx 14) (.Regidx 13) (.Regidx 14) (c.state) (c.q.topic)
    (reg13 _ _ ((prepare_read (by decide)).trans v43))
    (reg14 _ _ ((prepare_read (by decide)).trans off)) (put14 _ _)
  let m44 := advanceRegister c.base 43 m43 .x14 (topicSlot c.state c.q)
  obtain ⟨h43,l44⟩ := l43.writeReg (j:=44) e .x14 (topicSlot c.state c.q) rfl (by decide) rfl add43
  have r43 : Recorded c (event c.base 43) m43 m44 := h43.recorded rfl
  have rd44 : loadWord p m44 (topicSlot c.state c.q+16) = count c.q :=
    readCount e nz (d.same same)
  have p44 : m44.regs.get? .x14 = some (topicSlot c.state c.q) := advance_known _ _ _ _ _ (by decide)
  have ok44 : c.readable (topicSlot c.state c.q+16) 8 := ⟨rfl,(.inl (.inr (.inr ⟨_,topicSlotWord e,topicLoc c⟩)))⟩
  let m45 := advanceRegister c.base 44 m44 .x14 (count c.q)
  obtain ⟨h44,l45⟩ := l44.load (j:=45) (ptr:=topicSlot c.state c.q) (a:=topicSlot c.state c.q+16) (word:=count c.q) e
    (.Regidx 14) (.Regidx 14) 16 .x14 id rfl ok44 (alignRead e ok44) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p44)) rd44 put14 rfl (by decide) rfl
  have r44 : Recorded c (event c.base 44 (some (topicSlot c.state c.q+16,8))) m44 m45 := by
    apply h44.recorded
    change event c.base 44 ((m44.regs.get? .x14).map (fun x => (x + (16#64),8))) = _
    rw [p44]; rfl
  refine ⟨m45,r39 ( r40 ( r41 ( r42 ( r43 ( r44 ( .done _)))))),⟨l45,?_, ?_, ?_, ?_, ?_, ?_, same⟩⟩
  all_goals simp (disch := decide) only [m45,m44,m43,m42,m41,m40,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m39,sp,arg,state,limit]
structure Copying (c : Call) (p : Mapping) (s t : Machine) (src a n : Word) (m : Machine) : Prop where
  live : Live c p s t 57
  sp : t.regs.get? .x2 = some (c.frame)
  arg : t.regs.get? .x11 = some (c.input)
  xreg : t.regs.get? .x12 = some (a)
  state : t.regs.get? .x13 = some (c.state)
  fromPtr : t.regs.get? .x14 = some (src)
  left : t.regs.get? .x15 = some (n)
  mem : t.mem = (m).mem

structure Queued (c : Call) (p : Mapping) (s t : Machine) (a : Word) (m : Machine) : Prop where
  live : Live c p s t 64
  sp : t.regs.get? .x2 = some (c.frame)
  arg : t.regs.get? .x11 = some (c.input)
  xreg : t.regs.get? .x12 = some (a)
  state : t.regs.get? .x13 = some (c.state)
  mem : t.mem = (m).mem


theorem prepareCopyRun (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    {m : Machine} {a v : Word} (h : Writing c p s t 53 a v m)
    (d : Delta p c.payload (allocated c p s) m) :
    ∃ u, Segment c.base c.caller t (prepareCopy c) u ∧
      Copying c p s u (source c.state c.q) a (count c.q) m := by
  let m53 := t
  obtain ⟨l53,sp,arg,xreg,state,value,limit,mem⟩ := h
  have rd53 : loadWord p m53 (c.input+48) = c.q.topic :=
    readTopic e z nz (d.same mem)
  have p53 : m53.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m53,arg]
  have ok53 : c.readable (c.input+48) 8 := ⟨rfl,(.inr (.inr rfl))⟩
  let m54 := advanceRegister c.base 53 m53 .x14 (c.q.topic)
  obtain ⟨h53,l54⟩ := l53.load (j:=54) (ptr:=c.input) (a:=c.input+48) (word:=c.q.topic) e
    (.Regidx 11) (.Regidx 14) 48 .x14 id rfl ok53 (alignRead e ok53) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p53)) rd53 put14 rfl (by decide) rfl
  have r53 : Recorded c (event c.base 53 (some (c.input+48,8))) m53 m54 := by
    apply h53.recorded
    change event c.base 53 ((m53.regs.get? .x11).map (fun x => (x + (48#64),8))) = _
    rw [p53]; rfl
  have v54 : m54.regs.get? .x13 = some (c.state) := by
    simp (disch := decide) only [m54,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m53,state]
  have off : m54.regs.get? .x14 = some (c.q.topic) := advance_known _ _ _ _ _ (by decide)
  have add54 := Observed.RISCV64.execute_add (prepared c.base 54 m54) _
    (.Regidx 14) (.Regidx 13) (.Regidx 14) (c.state) (c.q.topic)
    (reg13 _ _ ((prepare_read (by decide)).trans v54))
    (reg14 _ _ ((prepare_read (by decide)).trans off)) (put14 _ _)
  let m55 := advanceRegister c.base 54 m54 .x14 (topicSlot c.state c.q)
  obtain ⟨h54,l55⟩ := l54.writeReg (j:=55) e .x14 (topicSlot c.state c.q) rfl (by decide) rfl add54
  have r54 : Recorded c (event c.base 54) m54 m55 := h54.recorded rfl
  have rd55 : loadWord p m55 (topicSlot c.state c.q+16) = count c.q :=
    readCount e nz (d.same mem)
  have p55 : m55.regs.get? .x14 = some (topicSlot c.state c.q) := advance_known _ _ _ _ _ (by decide)
  have ok55 : c.readable (topicSlot c.state c.q+16) 8 := ⟨rfl,(.inl (.inr (.inr ⟨_,topicSlotWord e,topicLoc c⟩)))⟩
  let m56 := advanceRegister c.base 55 m55 .x15 (count c.q)
  obtain ⟨h55,l56⟩ := l55.load (j:=56) (ptr:=topicSlot c.state c.q) (a:=topicSlot c.state c.q+16) (word:=count c.q) e
    (.Regidx 14) (.Regidx 15) 16 .x15 id rfl ok55 (alignRead e ok55) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p55)) rd55 put15 rfl (by decide) rfl
  have r55 : Recorded c (event c.base 55 (some (topicSlot c.state c.q+16,8))) m55 m56 := by
    apply h55.recorded
    change event c.base 55 ((m55.regs.get? .x14).map (fun x => (x + (16#64),8))) = _
    rw [p55]; rfl
  have v56 : m56.regs.get? .x14 = some (topicSlot c.state c.q) := by
    simp (disch := decide) only [m56,m55,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have add56 := Observed.RISCV64.execute_addi (prepared c.base 56 m56) _
    (.Regidx 14) (.Regidx 14) (32) (topicSlot c.state c.q) (reg14 _ _ ((prepare_read (by decide)).trans v56)) (put14 _ _)
  let m57 := advanceRegister c.base 56 m56 .x14 (source c.state c.q)
  obtain ⟨h56,l57⟩ := l56.writeReg (j:=57) e .x14 (source c.state c.q) rfl (by decide) rfl add56
  have r56 : Recorded c (event c.base 56) m56 m57 := h56.recorded rfl
  refine ⟨m57,r53 ( r54 ( r55 ( r56 ( .done _)))),⟨l57,?_, ?_, ?_, ?_, ?_, ?_, mem⟩⟩
  all_goals simp (disch := decide) only [m57,m56,m55,m54,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m53,sp,arg,state,xreg]

end Libp2p.GSSendGraft.RISCV64
