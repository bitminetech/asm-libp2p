import Proofs.GSSendPartialRISCV64CopyRun
import Proofs.GSSendPartialRISCV64Emit
import Proofs.GSSendPartialRISCV64Read
noncomputable section
namespace Libp2p.GSSendPartial.RISCV64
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
structure Loop (d : Word) (c : Call) (p : Mapping) (s t : Machine) (i : Fin 62) (a : Word) (m : Machine) : Prop where
  live : Live c p s t i
  sp : t.regs.get? .x2 = some c.frame
  arg : t.regs.get? .x11 = some d
  dst : t.regs.get? .x12 = some a
  src : t.regs.get? .x13 = some c.eventPtr
  mem : t.mem = m.mem

theorem beginWrite (e : Boundary c p s) (z : Reserved c p s)
    (h : Ready c p s t 24 (allocated c p s))
    (arg : t.regs.get? .x11 = some c.input) (off : t.regs.get? .x12 = some (place c.q)) :
    ∃ u, Segment c.base c.caller t (prepareWrite c) u ∧
      Loop c.input c p s u 27 c.origin (allocated c p s) := by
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
  have rd26 : loadWord p m26 (c.frame+24) = c.eventPtr := by
    rw [sameRead p (show m26.mem = (allocated c p s).mem from mem)]
    exact eventSaved e z
  have p26 : m26.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m26,m25,go_other,proceeded,redirected,advance_other,store_other,advance_known,m24,sp]
  have ok26 : c.readable (c.frame+24) 8 := ⟨rfl,(.inl (.inl (.inr (.inr (.inr rfl)))))⟩
  let m27 := advanceRegister c.base 26 m26 .x13 (c.eventPtr)
  obtain ⟨h26,l27⟩ := l26.load (j:=27) (ptr:=c.frame) (a:=c.frame+24) (word:=c.eventPtr) e
    (.Regidx 2) (.Regidx 13) 24 .x13 id rfl ok26 (alignRead e ok26) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p26)) rd26 put13 rfl (by decide) rfl
  have r26 : Recorded c (event c.base 26 (some (c.frame+24,8))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x2).map (fun x => (x + (24#64),8))) = _
    rw [p26]; rfl
  refine ⟨m27,r24 ( r25 ( r26 ( .done _))),⟨l27,?_,?_,?_,?_,mem⟩⟩
  all_goals simp (disch := decide) only [m27,m26,m25,m24,go_other,redirected,proceeded,stored_other,advance_other,store_other,advance_known,sp,arg,off]

variable {d a : Word} {m : Machine}

theorem readTag (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    (h : Loop d c p s t 27 a m) (lt : Delta p c.payload (allocated c p s) m)
    {tag : Word} (slot : FieldSlot c.input (d+48)) (key : loadWord p s (d+48) = tag) :
    ∃ u, Segment c.base c.caller t (readKey c d) u ∧
      Loop d c p s u (if tag = 0#64 then 53 else 29) a m ∧ u.regs.get? .x14 = some tag := by
  let m27 := t
  obtain ⟨l27,sp,arg,dst,src,mem⟩ := h
  have rd : loadWord p m27 (d+48) = tag := (fieldAllocated e z nz (lt.same mem) slot).trans key
  have p27 : m27.regs.get? .x11 = some (d) := arg
  have ok27 : c.readable (d+48) 8 := ⟨rfl,(fieldRead slot).2⟩
  let m28 := advanceRegister c.base 27 m27 .x14 (tag)
  obtain ⟨h27,l28⟩ := l27.load (j:=28) (ptr:=d) (a:=d+48) (word:=tag) e
    (.Regidx 11) (.Regidx 14) 48 .x14 id rfl ok27 (alignRead e ok27) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p27)) rd put14 rfl (by decide) rfl
  have r27 : Recorded c (event c.base 27 (some (d+48,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x11).map (fun x => (x + (48#64),8))) = _
    rw [p27]; rfl
  have v28 : m28.regs.get? .x14 = some (tag) := advance_known _ _ _ _ _ (by decide)
  let m29 := go c.base 28 53 m28 (tag = 0#64)
  obtain ⟨h28,l29⟩ := l28.choose (j:=53) (k:=29) e rfl (tag = 0#64)
    (branch28 e l28 v28)
  have r28 : Recorded c (event c.base 28) m28 m29 := h28.recorded rfl
  refine ⟨m29,r27 ( r28 ( .done _)),⟨l29,?_,?_,?_,?_,(go_mem _ _ _ _ _).trans mem⟩,?_⟩
  all_goals simp (disch := decide) only [m29,m28,m27,go_other,redirected,proceeded,stored_other,advance_other,store_other,advance_known,sp,arg,dst,src]

theorem writeStart (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    (h : Loop d c p s t 29 a m) (lt : Delta p c.payload (allocated c p s) m)
    {f : Part} {n : Nat} (room : Room c.input d (n+1))
    (key : t.regs.get? .x14 = some f.tag) (len : loadWord p s (d+56) = f.size)
    (fit : c.payload a) :
    ∃ u, Segment c.base c.caller t (writeKey c d a ++ threshold c) u ∧
      Writing d c p s u 33 (a+1) f.size (writeByte p m a (f.tag.truncate 8)) := by
  let m29 := t
  obtain ⟨l29,sp,arg,dst,src,mem⟩ := h
  have ptr29 : m29.regs.get? .x12 = some (a) := dst
  have src29 : m29.regs.get? .x14 = some (f.tag) := key
  let m30 := stored c p 29 m29 a (f.tag.truncate 8)
  obtain ⟨h29,l30⟩ := byteWrite e (j:=30) (v:=f.tag) l29 fit ptr29 (.Regidx 14)
    (reg14 _ _ ((prepare_read (by decide)).trans src29)) rfl rfl nz
  have r29 : Recorded c (event c.base 29 (some (a,1))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr29];simp
  have v30 : m30.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m30,go_other,proceeded,redirected,advance_other,store_other,advance_known,m29,stored_other,dst]
  have add30 := Observed.RISCV64.execute_addi (prepared c.base 30 m30) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v30)) (put12 _ _)
  let m31 := advanceRegister c.base 30 m30 .x12 (a+1)
  obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x12 (a+1) rfl (by decide) rfl add30
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  have same : m31.mem = (writeByte p m a (f.tag.truncate 8)).mem := byte_congr (a:=a) (p:=p) (v:=f.tag.truncate 8) mem
  have rd31 : loadWord p m31 (d+56) = f.size :=
    (fieldAllocated e z nz ((lt.byte fit (f.tag.truncate 8)).same same) room.len).trans len
  have p31 : m31.regs.get? .x11 = some (d) := by
    simp (disch := decide) only [m31,m30,go_other,proceeded,redirected,advance_other,store_other,advance_known,m29,stored_other,arg]
  have ok31 : c.readable (d+56) 8 := ⟨rfl,(fieldRead room.len).2⟩
  let m32 := advanceRegister c.base 31 m31 .x14 (f.size)
  obtain ⟨h31,l32⟩ := l31.load (j:=32) (ptr:=d) (a:=d+56) (word:=f.size) e
    (.Regidx 11) (.Regidx 14) 56 .x14 id rfl ok31 (alignRead e ok31) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p31)) rd31 put14 rfl (by decide) rfl
  have r31 : Recorded c (event c.base 31 (some (d+56,8))) m31 m32 := by
    apply h31.recorded
    change event c.base 31 ((m31.regs.get? .x11).map (fun x => (x + (56#64),8))) = _
    rw [p31]; rfl
  have add32 := Observed.RISCV64.execute_addi (prepared c.base 32 m32) _
    (.Regidx 0) (.Regidx 16) (128) (0) rfl (put16 _ _)
  let m33 := advanceRegister c.base 32 m32 .x16 (128)
  obtain ⟨h32,l33⟩ := l32.writeReg (j:=33) e .x16 (128) rfl (by decide) rfl add32
  have r32 : Recorded c (event c.base 32) m32 m33 := h32.recorded rfl
  refine ⟨m33,r29 ( r30 ( r31 ( r32 ( .done _)))),⟨l33,?_,?_,?_,?_,?_,?_,same⟩⟩
  all_goals simp (disch := decide) only [m33,m32,m31,m30,m29,go_other,redirected,proceeded,stored_other,advance_other,store_other,advance_known,sp,arg,dst,src]

theorem prepareRun (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    {w : Word} (h : Writing d c p s t 41 a w m) (lt : Delta p c.payload (allocated c p s) m)
    {f : Part} {n : Nat} (room : Room c.input d (n+1))
    (start : loadWord p s (d+64) = f.offset) (len : loadWord p s (d+56) = f.size) :
    ∃ u, Segment c.base c.caller t (prepareCopy c d) u ∧
      Copying d c p s u (c.eventPtr+f.offset) a f.size m := by
  let m41 := t
  obtain ⟨l41,sp,arg,dst,src,_,_,mem⟩ := h
  have rd41 : loadWord p m41 (d+64) = f.offset := (fieldAllocated e z nz (lt.same mem) room.off).trans start
  have p41 : m41.regs.get? .x11 = some (d) := arg
  have ok41 : c.readable (d+64) 8 := ⟨rfl,(fieldRead room.off).2⟩
  let m42 := advanceRegister c.base 41 m41 .x14 (f.offset)
  obtain ⟨h41,l42⟩ := l41.load (j:=42) (ptr:=d) (a:=d+64) (word:=f.offset) e
    (.Regidx 11) (.Regidx 14) 64 .x14 id rfl ok41 (alignRead e ok41) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p41)) rd41 put14 rfl (by decide) rfl
  have r41 : Recorded c (event c.base 41 (some (d+64,8))) m41 m42 := by
    apply h41.recorded
    change event c.base 41 ((m41.regs.get? .x11).map (fun x => (x + (64#64),8))) = _
    rw [p41]; rfl
  have v42 : m42.regs.get? .x14 = some (f.offset) := advance_known _ _ _ _ _ (by decide)
  have base42 : m42.regs.get? .x13 = some (c.eventPtr) := by
    simp (disch := decide) only [m42,go_other,proceeded,redirected,advance_other,store_other,advance_known,m41,src]
  have add42 := Observed.RISCV64.execute_add (prepared c.base 42 m42) _
    (.Regidx 14) (.Regidx 13) (.Regidx 14) (c.eventPtr) (f.offset)
    (reg13 _ _ ((prepare_read (by decide)).trans base42))
    (reg14 _ _ ((prepare_read (by decide)).trans v42)) (put14 _ _)
  let m43 := advanceRegister c.base 42 m42 .x14 (c.eventPtr+f.offset)
  obtain ⟨h42,l43⟩ := l42.writeReg (j:=43) e .x14 (c.eventPtr+f.offset) rfl (by decide) rfl add42
  have r42 : Recorded c (event c.base 42) m42 m43 := h42.recorded rfl
  have rd43 : loadWord p m43 (d+56) = f.size :=
    (fieldAllocated e z nz (lt.same (show m43.mem = m.mem from mem)) room.len).trans len
  have p43 : m43.regs.get? .x11 = some (d) := by
    simp (disch := decide) only [m43,m42,go_other,proceeded,redirected,advance_other,store_other,advance_known,m41,arg]
  have ok43 : c.readable (d+56) 8 := ⟨rfl,(fieldRead room.len).2⟩
  let m44 := advanceRegister c.base 43 m43 .x15 (f.size)
  obtain ⟨h43,l44⟩ := l43.load (j:=44) (ptr:=d) (a:=d+56) (word:=f.size) e
    (.Regidx 11) (.Regidx 15) 56 .x15 id rfl ok43 (alignRead e ok43) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p43)) rd43 put15 rfl (by decide) rfl
  have r43 : Recorded c (event c.base 43 (some (d+56,8))) m43 m44 := by
    apply h43.recorded
    change event c.base 43 ((m43.regs.get? .x11).map (fun x => (x + (56#64),8))) = _
    rw [p43]; rfl
  refine ⟨m44,r41 ( r42 ( r43 ( .done _))),⟨l44,?_,?_,?_,?_,?_,?_,mem⟩⟩
  all_goals simp (disch := decide) only [m44,m43,m42,m41,go_other,redirected,proceeded,stored_other,advance_other,store_other,advance_known,sp,arg,dst,src]

theorem nextPart (e : Boundary c p s) (h : Queued d c p s t a m) :
    ∃ u, Segment c.base c.caller t (writeNext c) u ∧ Loop (d+24) c p s u 27 a m := by
  let m51 := t
  obtain ⟨l51,sp,arg,dst,src,mem⟩ := h
  have add51 := Observed.RISCV64.execute_addi (prepared c.base 51 m51) _
    (.Regidx 11) (.Regidx 11) (24) (d) (reg11 _ _ ((prepare_read (by decide)).trans arg)) (put11 _ _)
  let m52 := advanceRegister c.base 51 m51 .x11 (d+24)
  obtain ⟨h51,l52⟩ := l51.writeReg (j:=52) e .x11 (d+24) rfl (by decide) rfl add51
  have r51 : Recorded c (event c.base 51) m51 m52 := h51.recorded rfl
  let m53 := redirect c.base 52 27 m52
  obtain ⟨h52,l53⟩ := l52.taken e (branch52 e l52)
  have r52 : Recorded c (event c.base 52) m52 m53 := h52.recorded rfl
  refine ⟨m53,r51 ( r52 ( .done _)),⟨l53,?_,?_,?_,?_,mem⟩⟩
  all_goals simp (disch := decide) only [m53,m52,m51,go_other,redirected,proceeded,stored_other,advance_other,store_other,advance_known,sp,arg,dst,src]

end Libp2p.GSSendPartial.RISCV64
