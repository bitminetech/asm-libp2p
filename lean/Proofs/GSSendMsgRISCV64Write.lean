import Proofs.GSSendMsgRISCV64Read
noncomputable section
namespace Libp2p.GSSendMsg.RISCV64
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
      Writing c p s u 31 (c.origin+1) (inner c.q) (writeByte p (allocated c p s) c.origin 18) := by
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
    (.Regidx 0) (.Regidx 14) (18) (0) rfl (put14 _ _)
  let m27 := advanceRegister c.base 26 m26 .x14 (18)
  obtain ⟨h26,l27⟩ := l26.writeReg (j:=27) e .x14 (18) rfl (by decide) rfl add26
  have r26 : Recorded c (event c.base 26) m26 m27 := h26.recorded rfl
  have ptr27 : m27.regs.get? .x12 = some (c.origin) := by
    simp (disch := decide) only [m27,m26,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have src27 : m27.regs.get? .x14 = some (18) := advance_known _ _ _ _ _ (by decide)
  let m28 := stored c p 27 m27 c.origin (18)
  obtain ⟨h27,l28⟩ := byteWrite e (j:=28) (v:=18) l27 fit ptr27 (.Regidx 14)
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
    ((Delta.refl p c.payload (allocated c p s)).byte fit 18).same (byte_congr (p:=p) (a:=c.origin) (v:=18) mem)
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
  refine ⟨m31,r24 ( r25 ( r26 ( r27 ( r28 ( r29 ( r30 ( .done _))))))),⟨l31,?_, ?_, ?_, ?_, ?_, ?_, byte_congr (a:=c.origin) (p:=p) (v:=18) mem⟩⟩
  all_goals simp (disch := decide) only [m31,m30,m29,m28,m27,m26,m25,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m24,sp,arg]

structure Moving (c : Call) (p : Mapping) (s t : Machine) (src a n : Word) (m : Machine) : Prop where
  live : Live c p s t 42
  sp : t.regs.get? .x2 = some (c.frame)
  arg : t.regs.get? .x11 = some (c.input)
  xreg : t.regs.get? .x12 = some (a)
  state : t.regs.get? .x13 = some (c.state)
  fromPtr : t.regs.get? .x14 = some (src)
  left : t.regs.get? .x15 = some (n)
  mem : t.mem = (m).mem

structure Moved (c : Call) (p : Mapping) (s t : Machine) (a : Word) (m : Machine) : Prop where
  live : Live c p s t 49
  sp : t.regs.get? .x2 = some (c.frame)
  arg : t.regs.get? .x11 = some (c.input)
  xreg : t.regs.get? .x12 = some (a)
  state : t.regs.get? .x13 = some (c.state)
  mem : t.mem = (m).mem


theorem prepareDataRun (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    {m : Machine} {a v : Word} (h : Writing c p s t 39 a v m)
    (d : Delta p c.payload (allocated c p s) m) :
    ∃ u, Segment c.base c.caller t (prepareData c) u ∧
      Moving c p s u (dataPtr c.state c.q) a (inner c.q) m := by
  let m39 := t
  obtain ⟨l39,sp,arg,xreg,state,value,limit,mem⟩ := h
  have rd39 : loadWord p m39 (c.input+64) = c.q.dataOff :=
    readStart e z nz (d.same mem)
  have p39 : m39.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m39,arg]
  have ok39 : c.readable (c.input+64) 8 := ⟨rfl,(.inr (.inr (.inr rfl)))⟩
  let m40 := advanceRegister c.base 39 m39 .x14 (c.q.dataOff)
  obtain ⟨h39,l40⟩ := l39.load (j:=40) (ptr:=c.input) (a:=c.input+64) (word:=c.q.dataOff) e
    (.Regidx 11) (.Regidx 14) 64 .x14 id rfl ok39 (alignRead e ok39) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p39)) rd39 put14 rfl (by decide) rfl
  have r39 : Recorded c (event c.base 39 (some (c.input+64,8))) m39 m40 := by
    apply h39.recorded
    change event c.base 39 ((m39.regs.get? .x11).map (fun x => (x + (64#64),8))) = _
    rw [p39]; rfl
  have v40 : m40.regs.get? .x13 = some (c.state) := by
    simp (disch := decide) only [m40,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m39,state]
  have off : m40.regs.get? .x14 = some (c.q.dataOff) := advance_known _ _ _ _ _ (by decide)
  have add40 := Observed.RISCV64.execute_add (prepared c.base 40 m40) _
    (.Regidx 14) (.Regidx 13) (.Regidx 14) (c.state) (c.q.dataOff)
    (reg13 _ _ ((prepare_read (by decide)).trans v40))
    (reg14 _ _ ((prepare_read (by decide)).trans off)) (put14 _ _)
  let m41 := advanceRegister c.base 40 m40 .x14 (dataPtr c.state c.q)
  obtain ⟨h40,l41⟩ := l40.writeReg (j:=41) e .x14 (dataPtr c.state c.q) rfl (by decide) rfl add40
  have r40 : Recorded c (event c.base 40) m40 m41 := h40.recorded rfl
  have rd41 : loadWord p m41 (c.input+56) = inner c.q := readLength e z nz (d.same mem)
  have p41 : m41.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m41,m40,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m39,arg]
  have ok41 : c.readable (c.input+56) 8 := ⟨rfl,(.inl (w56 c))⟩
  let m42 := advanceRegister c.base 41 m41 .x15 (inner c.q)
  obtain ⟨h41,l42⟩ := l41.load (j:=42) (ptr:=c.input) (a:=c.input+56) (word:=inner c.q) e
    (.Regidx 11) (.Regidx 15) 56 .x15 id rfl ok41 (alignRead e ok41) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p41)) rd41 put15 rfl (by decide) rfl
  have r41 : Recorded c (event c.base 41 (some (c.input+56,8))) m41 m42 := by
    apply h41.recorded
    change event c.base 41 ((m41.regs.get? .x11).map (fun x => (x + (56#64),8))) = _
    rw [p41]; rfl
  refine ⟨m42,r39 ( r40 ( r41 ( .done _))),⟨l42,?_, ?_, ?_, ?_, ?_, ?_, mem⟩⟩
  all_goals simp (disch := decide) only [m42,m41,m40,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m39,sp,arg,state,xreg]

theorem keyRun (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    {m : Machine} {a : Word} (h : Moved c p s t a m)
    (delta : Delta p c.payload (allocated c p s) m) (fit : c.payload a) :
    ∃ u, Segment c.base c.caller t (writeKey c a) u ∧
      Writing c p s u 56 (a+1) (count c.q) (writeByte p m a 34) := by
  let m49 := t
  obtain ⟨l49,sp,arg,xreg,state,mem⟩ := h
  have add49 := Observed.RISCV64.execute_addi (prepared c.base 49 m49) _
    (.Regidx 0) (.Regidx 14) (34) (0) rfl (put14 _ _)
  let m50 := advanceRegister c.base 49 m49 .x14 (34)
  obtain ⟨h49,l50⟩ := l49.writeReg (j:=50) e .x14 (34) rfl (by decide) rfl add49
  have r49 : Recorded c (event c.base 49) m49 m50 := h49.recorded rfl
  have ptr50 : m50.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m50,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m49,xreg]
  have src50 : m50.regs.get? .x14 = some (34) := advance_known _ _ _ _ _ (by decide)
  let m51 := stored c p 50 m50 a (34)
  obtain ⟨h50,l51⟩ := byteWrite e (j:=51) (v:=34) l50 fit ptr50 (.Regidx 14)
    (reg14 _ _ ((prepare_read (by decide)).trans src50)) rfl rfl nz
  have r50 : Recorded c (event c.base 50 (some (a,1))) m50 m51 := by
    apply h50.recorded
    change event c.base 50 ((m50.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr50];simp
  have v51 : m51.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m51,m50,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m49,xreg]
  have add51 := Observed.RISCV64.execute_addi (prepared c.base 51 m51) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v51)) (put12 _ _)
  let m52 := advanceRegister c.base 51 m51 .x12 (a+1)
  obtain ⟨h51,l52⟩ := l51.writeReg (j:=52) e .x12 (a+1) rfl (by decide) rfl add51
  have r51 : Recorded c (event c.base 51) m51 m52 := h51.recorded rfl
  have d := delta.byte fit 34
  have same : m52.mem = (writeByte p m a 34).mem := byte_congr (a:=a) (p:=p) (v:=34) mem
  have rd52 : loadWord p m52 (c.input+48) = c.q.topic :=
    readTopic e z nz (d.same same)
  have p52 : m52.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m52,m51,m50,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m49,arg]
  have ok52 : c.readable (c.input+48) 8 := ⟨rfl,(.inr (.inr (.inl rfl)))⟩
  let m53 := advanceRegister c.base 52 m52 .x14 (c.q.topic)
  obtain ⟨h52,l53⟩ := l52.load (j:=53) (ptr:=c.input) (a:=c.input+48) (word:=c.q.topic) e
    (.Regidx 11) (.Regidx 14) 48 .x14 id rfl ok52 (alignRead e ok52) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p52)) rd52 put14 rfl (by decide) rfl
  have r52 : Recorded c (event c.base 52 (some (c.input+48,8))) m52 m53 := by
    apply h52.recorded
    change event c.base 52 ((m52.regs.get? .x11).map (fun x => (x + (48#64),8))) = _
    rw [p52]; rfl
  have v53 : m53.regs.get? .x13 = some (c.state) := by
    simp (disch := decide) only [m53,m52,m51,m50,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m49,state]
  have off : m53.regs.get? .x14 = some (c.q.topic) := advance_known _ _ _ _ _ (by decide)
  have add53 := Observed.RISCV64.execute_add (prepared c.base 53 m53) _
    (.Regidx 14) (.Regidx 13) (.Regidx 14) (c.state) (c.q.topic)
    (reg13 _ _ ((prepare_read (by decide)).trans v53))
    (reg14 _ _ ((prepare_read (by decide)).trans off)) (put14 _ _)
  let m54 := advanceRegister c.base 53 m53 .x14 (topicSlot c.state c.q)
  obtain ⟨h53,l54⟩ := l53.writeReg (j:=54) e .x14 (topicSlot c.state c.q) rfl (by decide) rfl add53
  have r53 : Recorded c (event c.base 53) m53 m54 := h53.recorded rfl
  have rd54 : loadWord p m54 (topicSlot c.state c.q+16) = count c.q :=
    readCount e nz (d.same same)
  have p54 : m54.regs.get? .x14 = some (topicSlot c.state c.q) := advance_known _ _ _ _ _ (by decide)
  have ok54 : c.readable (topicSlot c.state c.q+16) 8 := ⟨rfl,(.inl (.inr (.inr ⟨_,topicSlotWord e,topicLoc c⟩)))⟩
  let m55 := advanceRegister c.base 54 m54 .x14 (count c.q)
  obtain ⟨h54,l55⟩ := l54.load (j:=55) (ptr:=topicSlot c.state c.q) (a:=topicSlot c.state c.q+16) (word:=count c.q) e
    (.Regidx 14) (.Regidx 14) 16 .x14 id rfl ok54 (alignRead e ok54) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p54)) rd54 put14 rfl (by decide) rfl
  have r54 : Recorded c (event c.base 54 (some (topicSlot c.state c.q+16,8))) m54 m55 := by
    apply h54.recorded
    change event c.base 54 ((m54.regs.get? .x14).map (fun x => (x + (16#64),8))) = _
    rw [p54]; rfl
  have add55 := Observed.RISCV64.execute_addi (prepared c.base 55 m55) _
    (.Regidx 0) (.Regidx 16) (128) (0) rfl (put16 _ _)
  let m56 := advanceRegister c.base 55 m55 .x16 (128)
  obtain ⟨h55,l56⟩ := l55.writeReg (j:=56) e .x16 (128) rfl (by decide) rfl add55
  have r55 : Recorded c (event c.base 55) m55 m56 := h55.recorded rfl
  refine ⟨m56,r49 ( r50 ( r51 ( r52 ( r53 ( r54 ( r55 ( .done _))))))),⟨l56,?_, ?_, ?_, ?_, ?_, ?_, same⟩⟩
  all_goals simp (disch := decide) only [m56,m55,m54,m53,m52,m51,m50,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m49,sp,arg,state]

structure Copying (c : Call) (p : Mapping) (s t : Machine) (src a n : Word) (m : Machine) : Prop where
  live : Live c p s t 68
  sp : t.regs.get? .x2 = some (c.frame)
  arg : t.regs.get? .x11 = some (c.input)
  xreg : t.regs.get? .x12 = some (a)
  state : t.regs.get? .x13 = some (c.state)
  fromPtr : t.regs.get? .x14 = some (src)
  left : t.regs.get? .x15 = some (n)
  mem : t.mem = (m).mem

structure Queued (c : Call) (p : Mapping) (s t : Machine) (a : Word) (m : Machine) : Prop where
  live : Live c p s t 75
  sp : t.regs.get? .x2 = some (c.frame)
  arg : t.regs.get? .x11 = some (c.input)
  xreg : t.regs.get? .x12 = some (a)
  state : t.regs.get? .x13 = some (c.state)
  mem : t.mem = (m).mem


theorem prepareCopyRun (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    {m : Machine} {a v : Word} (h : Writing c p s t 64 a v m)
    (d : Delta p c.payload (allocated c p s) m) :
    ∃ u, Segment c.base c.caller t (prepareCopy c) u ∧
      Copying c p s u (source c.state c.q) a (count c.q) m := by
  let m64 := t
  obtain ⟨l64,sp,arg,xreg,state,value,limit,mem⟩ := h
  have rd64 : loadWord p m64 (c.input+48) = c.q.topic :=
    readTopic e z nz (d.same mem)
  have p64 : m64.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m64,arg]
  have ok64 : c.readable (c.input+48) 8 := ⟨rfl,(.inr (.inr (.inl rfl)))⟩
  let m65 := advanceRegister c.base 64 m64 .x14 (c.q.topic)
  obtain ⟨h64,l65⟩ := l64.load (j:=65) (ptr:=c.input) (a:=c.input+48) (word:=c.q.topic) e
    (.Regidx 11) (.Regidx 14) 48 .x14 id rfl ok64 (alignRead e ok64) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p64)) rd64 put14 rfl (by decide) rfl
  have r64 : Recorded c (event c.base 64 (some (c.input+48,8))) m64 m65 := by
    apply h64.recorded
    change event c.base 64 ((m64.regs.get? .x11).map (fun x => (x + (48#64),8))) = _
    rw [p64]; rfl
  have v65 : m65.regs.get? .x13 = some (c.state) := by
    simp (disch := decide) only [m65,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m64,state]
  have off : m65.regs.get? .x14 = some (c.q.topic) := advance_known _ _ _ _ _ (by decide)
  have add65 := Observed.RISCV64.execute_add (prepared c.base 65 m65) _
    (.Regidx 14) (.Regidx 13) (.Regidx 14) (c.state) (c.q.topic)
    (reg13 _ _ ((prepare_read (by decide)).trans v65))
    (reg14 _ _ ((prepare_read (by decide)).trans off)) (put14 _ _)
  let m66 := advanceRegister c.base 65 m65 .x14 (topicSlot c.state c.q)
  obtain ⟨h65,l66⟩ := l65.writeReg (j:=66) e .x14 (topicSlot c.state c.q) rfl (by decide) rfl add65
  have r65 : Recorded c (event c.base 65) m65 m66 := h65.recorded rfl
  have rd66 : loadWord p m66 (topicSlot c.state c.q+16) = count c.q :=
    readCount e nz (d.same mem)
  have p66 : m66.regs.get? .x14 = some (topicSlot c.state c.q) := advance_known _ _ _ _ _ (by decide)
  have ok66 : c.readable (topicSlot c.state c.q+16) 8 := ⟨rfl,(.inl (.inr (.inr ⟨_,topicSlotWord e,topicLoc c⟩)))⟩
  let m67 := advanceRegister c.base 66 m66 .x15 (count c.q)
  obtain ⟨h66,l67⟩ := l66.load (j:=67) (ptr:=topicSlot c.state c.q) (a:=topicSlot c.state c.q+16) (word:=count c.q) e
    (.Regidx 14) (.Regidx 15) 16 .x15 id rfl ok66 (alignRead e ok66) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p66)) rd66 put15 rfl (by decide) rfl
  have r66 : Recorded c (event c.base 66 (some (topicSlot c.state c.q+16,8))) m66 m67 := by
    apply h66.recorded
    change event c.base 66 ((m66.regs.get? .x14).map (fun x => (x + (16#64),8))) = _
    rw [p66]; rfl
  have v67 : m67.regs.get? .x14 = some (topicSlot c.state c.q) := by
    simp (disch := decide) only [m67,m66,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have add67 := Observed.RISCV64.execute_addi (prepared c.base 67 m67) _
    (.Regidx 14) (.Regidx 14) (32) (topicSlot c.state c.q) (reg14 _ _ ((prepare_read (by decide)).trans v67)) (put14 _ _)
  let m68 := advanceRegister c.base 67 m67 .x14 (source c.state c.q)
  obtain ⟨h67,l68⟩ := l67.writeReg (j:=68) e .x14 (source c.state c.q) rfl (by decide) rfl add67
  have r67 : Recorded c (event c.base 67) m67 m68 := h67.recorded rfl
  refine ⟨m68,r64 ( r65 ( r66 ( r67 ( .done _)))),⟨l68,?_, ?_, ?_, ?_, ?_, ?_, mem⟩⟩
  all_goals simp (disch := decide) only [m68,m67,m66,m65,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m64,sp,arg,state,xreg]

end Libp2p.GSSendMsg.RISCV64
