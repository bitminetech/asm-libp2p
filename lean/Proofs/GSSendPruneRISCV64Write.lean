import Proofs.GSSendPruneRISCV64Read
noncomputable section
namespace Libp2p.GSSendPrune.RISCV64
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
    (h : Ready c p s t 29 (allocated c p s))
    (arg : t.regs.get? .x11 = some c.input) (off : t.regs.get? .x12 = some (place c.q))
    (fit : c.payload c.origin) :
    ∃ u, Segment c.base c.caller t (prepareWrite c c.origin) u ∧
      Writing c p s u 36 (c.origin+1) (inner c.q) (writeByte p (allocated c p s) c.origin 34) := by
  let m29 := t
  obtain ⟨l29,sp,mem⟩ := h
  have rd29 : loadWord p m29 (c.frame+8) = c.state := by
    rw [sameRead p mem]; exact (pointers e z).1
  have p29 : m29.regs.get? .x2 = some (c.frame) := sp
  have ok29 : c.readable (c.frame+8) 8 := ⟨rfl,.inl (.inl (.inr (.inl rfl)))⟩
  let m30 := advanceRegister c.base 29 m29 .x13 (c.state)
  obtain ⟨h29,l30⟩ := l29.load (j:=30) (ptr:=c.frame) (a:=c.frame+8) (word:=c.state) e
    (.Regidx 2) (.Regidx 13) 8 .x13 id rfl ok29 (alignRead e ok29) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p29)) rd29 put13 rfl (by decide) rfl
  have r29 : Recorded c (event c.base 29 (some (c.frame+8,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x2).map (fun x => (x + (8#64),8))) = _
    rw [p29]; rfl
  have v30 : m30.regs.get? .x13 = some (c.state) := advance_known _ _ _ _ _ (by decide)
  have offset : m30.regs.get? .x12 = some (place c.q) := by
    simp (disch := decide) only [m30,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m29,off]
  have add30 := Observed.RISCV64.execute_add (prepared c.base 30 m30) _
    (.Regidx 12) (.Regidx 13) (.Regidx 12) (c.state) (place c.q)
    (reg13 _ _ ((prepare_read (by decide)).trans v30))
    (reg12 _ _ ((prepare_read (by decide)).trans offset)) (put12 _ _)
  let m31 := advanceRegister c.base 30 m30 .x12 (c.origin)
  obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x12 (c.origin) rfl (by decide) rfl add30
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  have add31 := Observed.RISCV64.execute_addi (prepared c.base 31 m31) _
    (.Regidx 0) (.Regidx 14) (34) (0) rfl (put14 _ _)
  let m32 := advanceRegister c.base 31 m31 .x14 (34)
  obtain ⟨h31,l32⟩ := l31.writeReg (j:=32) e .x14 (34) rfl (by decide) rfl add31
  have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl
  have ptr32 : m32.regs.get? .x12 = some (c.origin) := by
    simp (disch := decide) only [m32,m31,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have src32 : m32.regs.get? .x14 = some (34) := advance_known _ _ _ _ _ (by decide)
  let m33 := stored c p 32 m32 c.origin (34)
  obtain ⟨h32,l33⟩ := byteWrite e (j:=33) (v:=34) l32 fit ptr32 (.Regidx 14)
    (reg14 _ _ ((prepare_read (by decide)).trans src32)) rfl rfl nz
  have r32 : Recorded c (event c.base 32 (some (c.origin,1))) m32 m33 := by
    apply h32.recorded
    change event c.base 32 ((m32.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr32];simp
  have v33 : m33.regs.get? .x12 = some (c.origin) := by
    simp (disch := decide) only [m33,m32,m31,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have add33 := Observed.RISCV64.execute_addi (prepared c.base 33 m33) _
    (.Regidx 12) (.Regidx 12) (1) (c.origin) (reg12 _ _ ((prepare_read (by decide)).trans v33)) (put12 _ _)
  let m34 := advanceRegister c.base 33 m33 .x12 (c.origin+1)
  obtain ⟨h33,l34⟩ := l33.writeReg (j:=34) e .x12 (c.origin+1) rfl (by decide) rfl add33
  have r33 : Recorded c (event c.base 33) m33 m34 := h33.recorded rfl
  have d : Delta p c.payload (allocated c p s) m34 :=
    ((Delta.refl p c.payload (allocated c p s)).byte fit 34).same (byte_congr (p:=p) (a:=c.origin) (v:=34) mem)
  have rd34 := readLength e z nz d
  have p34 : m34.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m29,arg]
  have ok34 : c.readable (c.input+56) 8 := ⟨rfl,.inl (w56 c)⟩
  let m35 := advanceRegister c.base 34 m34 .x14 (inner c.q)
  obtain ⟨h34,l35⟩ := l34.load (j:=35) (ptr:=c.input) (a:=c.input+56) (word:=inner c.q) e
    (.Regidx 11) (.Regidx 14) 56 .x14 id rfl ok34 (alignRead e ok34) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p34)) rd34 put14 rfl (by decide) rfl
  have r34 : Recorded c (event c.base 34 (some (c.input+56,8))) m34 m35 := by
    apply h34.recorded
    change event c.base 34 ((m34.regs.get? .x11).map (fun x => (x + (56#64),8))) = _
    rw [p34]; rfl
  have add35 := Observed.RISCV64.execute_addi (prepared c.base 35 m35) _
    (.Regidx 0) (.Regidx 16) (128) (0) rfl (put16 _ _)
  let m36 := advanceRegister c.base 35 m35 .x16 (128)
  obtain ⟨h35,l36⟩ := l35.writeReg (j:=36) e .x16 (128) rfl (by decide) rfl add35
  have r35 : Recorded c (event c.base 35) m35 m36 := h35.recorded rfl
  refine ⟨m36,r29 ( r30 ( r31 ( r32 ( r33 ( r34 ( r35 ( .done _))))))),⟨l36,?_, ?_, ?_, ?_, ?_, ?_, byte_congr (a:=c.origin) (p:=p) (v:=34) mem⟩⟩
  all_goals simp (disch := decide) only [m36,m35,m34,m33,m32,m31,m30,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m29,sp,arg]

theorem keyRun (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    {m : Machine} {a v : Word} (h : Writing c p s t 44 a v m)
    (delta : Delta p c.payload (allocated c p s) m) (fit : c.payload a) :
    ∃ u, Segment c.base c.caller t (writeKey c a) u ∧
      Writing c p s u 50 (a+1) (count c.q) (writeByte p m a 10) := by
  let m44 := t
  obtain ⟨l44,sp,arg,xreg,state,value,limit,mem⟩ := h
  have add44 := Observed.RISCV64.execute_addi (prepared c.base 44 m44) _
    (.Regidx 0) (.Regidx 14) (10) (0) rfl (put14 _ _)
  let m45 := advanceRegister c.base 44 m44 .x14 (10)
  obtain ⟨h44,l45⟩ := l44.writeReg (j:=45) e .x14 (10) rfl (by decide) rfl add44
  have r44 : Recorded c (event c.base 44) m44 m45 := h44.recorded rfl
  have ptr45 : m45.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m45,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m44,xreg]
  have src45 : m45.regs.get? .x14 = some (10) := advance_known _ _ _ _ _ (by decide)
  let m46 := stored c p 45 m45 a (10)
  obtain ⟨h45,l46⟩ := byteWrite e (j:=46) (v:=10) l45 fit ptr45 (.Regidx 14)
    (reg14 _ _ ((prepare_read (by decide)).trans src45)) rfl rfl nz
  have r45 : Recorded c (event c.base 45 (some (a,1))) m45 m46 := by
    apply h45.recorded
    change event c.base 45 ((m45.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr45];simp
  have v46 : m46.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m46,m45,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m44,xreg]
  have add46 := Observed.RISCV64.execute_addi (prepared c.base 46 m46) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v46)) (put12 _ _)
  let m47 := advanceRegister c.base 46 m46 .x12 (a+1)
  obtain ⟨h46,l47⟩ := l46.writeReg (j:=47) e .x12 (a+1) rfl (by decide) rfl add46
  have r46 : Recorded c (event c.base 46) m46 m47 := h46.recorded rfl
  have d := delta.byte fit 10
  have same : m47.mem = (writeByte p m a 10).mem := byte_congr (a:=a) (p:=p) (v:=10) mem
  have rd47 : loadWord p m47 (c.input+48) = c.q.topic :=
    readTopic e z nz (d.same same)
  have p47 : m47.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m47,m46,m45,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m44,arg]
  have ok47 : c.readable (c.input+48) 8 := ⟨rfl,(.inr (.inr (.inl rfl)))⟩
  let m48 := advanceRegister c.base 47 m47 .x14 (c.q.topic)
  obtain ⟨h47,l48⟩ := l47.load (j:=48) (ptr:=c.input) (a:=c.input+48) (word:=c.q.topic) e
    (.Regidx 11) (.Regidx 14) 48 .x14 id rfl ok47 (alignRead e ok47) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p47)) rd47 put14 rfl (by decide) rfl
  have r47 : Recorded c (event c.base 47 (some (c.input+48,8))) m47 m48 := by
    apply h47.recorded
    change event c.base 47 ((m47.regs.get? .x11).map (fun x => (x + (48#64),8))) = _
    rw [p47]; rfl
  have v48 : m48.regs.get? .x13 = some (c.state) := by
    simp (disch := decide) only [m48,m47,m46,m45,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m44,state]
  have off : m48.regs.get? .x14 = some (c.q.topic) := advance_known _ _ _ _ _ (by decide)
  have add48 := Observed.RISCV64.execute_add (prepared c.base 48 m48) _
    (.Regidx 14) (.Regidx 13) (.Regidx 14) (c.state) (c.q.topic)
    (reg13 _ _ ((prepare_read (by decide)).trans v48))
    (reg14 _ _ ((prepare_read (by decide)).trans off)) (put14 _ _)
  let m49 := advanceRegister c.base 48 m48 .x14 (topicSlot c.state c.q)
  obtain ⟨h48,l49⟩ := l48.writeReg (j:=49) e .x14 (topicSlot c.state c.q) rfl (by decide) rfl add48
  have r48 : Recorded c (event c.base 48) m48 m49 := h48.recorded rfl
  have rd49 : loadWord p m49 (topicSlot c.state c.q+16) = count c.q :=
    readCount e nz (d.same same)
  have p49 : m49.regs.get? .x14 = some (topicSlot c.state c.q) := advance_known _ _ _ _ _ (by decide)
  have ok49 : c.readable (topicSlot c.state c.q+16) 8 := ⟨rfl,(.inl (.inr (.inr ⟨_,topicSlotWord e,topicLoc c⟩)))⟩
  let m50 := advanceRegister c.base 49 m49 .x14 (count c.q)
  obtain ⟨h49,l50⟩ := l49.load (j:=50) (ptr:=topicSlot c.state c.q) (a:=topicSlot c.state c.q+16) (word:=count c.q) e
    (.Regidx 14) (.Regidx 14) 16 .x14 id rfl ok49 (alignRead e ok49) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p49)) rd49 put14 rfl (by decide) rfl
  have r49 : Recorded c (event c.base 49 (some (topicSlot c.state c.q+16,8))) m49 m50 := by
    apply h49.recorded
    change event c.base 49 ((m49.regs.get? .x14).map (fun x => (x + (16#64),8))) = _
    rw [p49]; rfl
  refine ⟨m50,r44 ( r45 ( r46 ( r47 ( r48 ( r49 ( .done _)))))),⟨l50,?_, ?_, ?_, ?_, ?_, ?_, same⟩⟩
  all_goals simp (disch := decide) only [m50,m49,m48,m47,m46,m45,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m44,sp,arg,state,limit]
structure Copying (c : Call) (p : Mapping) (s t : Machine) (src a n : Word) (m : Machine) : Prop where
  live : Live c p s t 62
  sp : t.regs.get? .x2 = some (c.frame)
  arg : t.regs.get? .x11 = some (c.input)
  xreg : t.regs.get? .x12 = some (a)
  state : t.regs.get? .x13 = some (c.state)
  fromPtr : t.regs.get? .x14 = some (src)
  left : t.regs.get? .x15 = some (n)
  mem : t.mem = (m).mem

structure Queued (c : Call) (p : Mapping) (s t : Machine) (a : Word) (m : Machine) : Prop where
  live : Live c p s t 69
  sp : t.regs.get? .x2 = some (c.frame)
  arg : t.regs.get? .x11 = some (c.input)
  xreg : t.regs.get? .x12 = some (a)
  state : t.regs.get? .x13 = some (c.state)
  mem : t.mem = (m).mem


theorem prepareCopyRun (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    {m : Machine} {a v : Word} (h : Writing c p s t 58 a v m)
    (d : Delta p c.payload (allocated c p s) m) :
    ∃ u, Segment c.base c.caller t (prepareCopy c) u ∧
      Copying c p s u (source c.state c.q) a (count c.q) m := by
  let m58 := t
  obtain ⟨l58,sp,arg,xreg,state,value,limit,mem⟩ := h
  have rd58 : loadWord p m58 (c.input+48) = c.q.topic :=
    readTopic e z nz (d.same mem)
  have p58 : m58.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m58,arg]
  have ok58 : c.readable (c.input+48) 8 := ⟨rfl,(.inr (.inr (.inl rfl)))⟩
  let m59 := advanceRegister c.base 58 m58 .x14 (c.q.topic)
  obtain ⟨h58,l59⟩ := l58.load (j:=59) (ptr:=c.input) (a:=c.input+48) (word:=c.q.topic) e
    (.Regidx 11) (.Regidx 14) 48 .x14 id rfl ok58 (alignRead e ok58) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p58)) rd58 put14 rfl (by decide) rfl
  have r58 : Recorded c (event c.base 58 (some (c.input+48,8))) m58 m59 := by
    apply h58.recorded
    change event c.base 58 ((m58.regs.get? .x11).map (fun x => (x + (48#64),8))) = _
    rw [p58]; rfl
  have v59 : m59.regs.get? .x13 = some (c.state) := by
    simp (disch := decide) only [m59,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m58,state]
  have off : m59.regs.get? .x14 = some (c.q.topic) := advance_known _ _ _ _ _ (by decide)
  have add59 := Observed.RISCV64.execute_add (prepared c.base 59 m59) _
    (.Regidx 14) (.Regidx 13) (.Regidx 14) (c.state) (c.q.topic)
    (reg13 _ _ ((prepare_read (by decide)).trans v59))
    (reg14 _ _ ((prepare_read (by decide)).trans off)) (put14 _ _)
  let m60 := advanceRegister c.base 59 m59 .x14 (topicSlot c.state c.q)
  obtain ⟨h59,l60⟩ := l59.writeReg (j:=60) e .x14 (topicSlot c.state c.q) rfl (by decide) rfl add59
  have r59 : Recorded c (event c.base 59) m59 m60 := h59.recorded rfl
  have rd60 : loadWord p m60 (topicSlot c.state c.q+16) = count c.q :=
    readCount e nz (d.same mem)
  have p60 : m60.regs.get? .x14 = some (topicSlot c.state c.q) := advance_known _ _ _ _ _ (by decide)
  have ok60 : c.readable (topicSlot c.state c.q+16) 8 := ⟨rfl,(.inl (.inr (.inr ⟨_,topicSlotWord e,topicLoc c⟩)))⟩
  let m61 := advanceRegister c.base 60 m60 .x15 (count c.q)
  obtain ⟨h60,l61⟩ := l60.load (j:=61) (ptr:=topicSlot c.state c.q) (a:=topicSlot c.state c.q+16) (word:=count c.q) e
    (.Regidx 14) (.Regidx 15) 16 .x15 id rfl ok60 (alignRead e ok60) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p60)) rd60 put15 rfl (by decide) rfl
  have r60 : Recorded c (event c.base 60 (some (topicSlot c.state c.q+16,8))) m60 m61 := by
    apply h60.recorded
    change event c.base 60 ((m60.regs.get? .x14).map (fun x => (x + (16#64),8))) = _
    rw [p60]; rfl
  have v61 : m61.regs.get? .x14 = some (topicSlot c.state c.q) := by
    simp (disch := decide) only [m61,m60,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have add61 := Observed.RISCV64.execute_addi (prepared c.base 61 m61) _
    (.Regidx 14) (.Regidx 14) (32) (topicSlot c.state c.q) (reg14 _ _ ((prepare_read (by decide)).trans v61)) (put14 _ _)
  let m62 := advanceRegister c.base 61 m61 .x14 (source c.state c.q)
  obtain ⟨h61,l62⟩ := l61.writeReg (j:=62) e .x14 (source c.state c.q) rfl (by decide) rfl add61
  have r61 : Recorded c (event c.base 61) m61 m62 := h61.recorded rfl
  refine ⟨m62,r58 ( r59 ( r60 ( r61 ( .done _)))),⟨l62,?_, ?_, ?_, ?_, ?_, ?_, mem⟩⟩
  all_goals simp (disch := decide) only [m62,m61,m60,m59,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m58,sp,arg,state,xreg]

end Libp2p.GSSendPrune.RISCV64
