import Proofs.GSSendIdsRISCV64CopyRun
import Proofs.GSSendIdsRISCV64Emit
import Proofs.GSSendIdsRISCV64Read
noncomputable section
namespace Libp2p.GSSendIds.RISCV64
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
structure Loop (d : Word) (c : Call) (p : Mapping) (s t : Machine) (i : Fin 58) (a : Word) (m : Machine) : Prop where
  live : Live c p s t i
  sp : t.regs.get? .x2 = some c.frame
  arg : t.regs.get? .x11 = some d
  dst : t.regs.get? .x12 = some a
  src : t.regs.get? .x13 = some c.state
  mem : t.mem = m.mem

theorem beginWrite (e : Boundary c p s) (z : Reserved c p s)
    (h : Ready c p s t 19 (allocated c p s))
    (arg : t.regs.get? .x11 = some c.input) (off : t.regs.get? .x12 = some (place c.q)) :
    ∃ u, Segment c.base c.caller t (prepareWrite c) u ∧
      Loop c.input c p s u 22 c.origin (allocated c p s) := by
  let m19 := t
  obtain ⟨l19,sp,mem⟩ := h
  have rd19 : loadWord p m19 (c.frame+8) = c.state := by
    rw [sameRead p mem]; exact (pointers e z).1
  have p19 : m19.regs.get? .x2 = some (c.frame) := sp
  have ok19 : c.readable (c.frame+8) 8 := ⟨rfl,.inl (.inl (.inr (.inl rfl)))⟩
  let m20 := advanceRegister c.base 19 m19 .x13 (c.state)
  obtain ⟨h19,l20⟩ := l19.load (j:=20) (ptr:=c.frame) (a:=c.frame+8) (word:=c.state) e
    (.Regidx 2) (.Regidx 13) 8 .x13 id rfl ok19 (alignRead e ok19) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p19)) rd19 put13 rfl (by decide) rfl
  have r19 : Recorded c (event c.base 19 (some (c.frame+8,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x2).map (fun x => (x + (8#64),8))) = _
    rw [p19]; rfl
  have v20 : m20.regs.get? .x13 = some (c.state) := advance_known _ _ _ _ _ (by decide)
  have offset : m20.regs.get? .x12 = some (place c.q) := by
    simp (disch := decide) only [m20,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m19,off]
  have add20 := Observed.RISCV64.execute_add (prepared c.base 20 m20) _
    (.Regidx 12) (.Regidx 13) (.Regidx 12) (c.state) (place c.q)
    (reg13 _ _ ((prepare_read (by decide)).trans v20))
    (reg12 _ _ ((prepare_read (by decide)).trans offset)) (put12 _ _)
  let m21 := advanceRegister c.base 20 m20 .x12 (c.origin)
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x12 (c.origin) rfl (by decide) rfl add20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have rd21 : loadWord p m21 (c.frame+24) = c.state := by
    rw [sameRead p (show m21.mem = (allocated c p s).mem from mem)]
    exact eventSaved e z
  have p21 : m21.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m21,m20,go_other,proceeded,redirected,advance_other,store_other,advance_known,m19,sp]
  have ok21 : c.readable (c.frame+24) 8 := ⟨rfl,(.inl (.inl (.inr (.inr (.inr rfl)))))⟩
  let m22 := advanceRegister c.base 21 m21 .x13 (c.state)
  obtain ⟨h21,l22⟩ := l21.load (j:=22) (ptr:=c.frame) (a:=c.frame+24) (word:=c.state) e
    (.Regidx 2) (.Regidx 13) 24 .x13 id rfl ok21 (alignRead e ok21) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p21)) rd21 put13 rfl (by decide) rfl
  have r21 : Recorded c (event c.base 21 (some (c.frame+24,8))) m21 m22 := by
    apply h21.recorded
    change event c.base 21 ((m21.regs.get? .x2).map (fun x => (x + (24#64),8))) = _
    rw [p21]; rfl
  refine ⟨m22,r19 ( r20 ( r21 ( .done _))),⟨l22,?_,?_,?_,?_,mem⟩⟩
  all_goals simp (disch := decide) only [m22,m21,m20,m19,go_other,redirected,proceeded,stored_other,advance_other,store_other,advance_known,sp,arg,off]

variable {d a : Word} {m : Machine}

theorem readTag (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    (h : Loop d c p s t 22 a m) (lt : Delta p c.payload (allocated c p s) m)
    {tag : Word} (slot : FieldSlot c.input (d+48)) (key : loadWord p s (d+48) = tag) :
    ∃ u, Segment c.base c.caller t (readKey c d) u ∧
      Loop d c p s u (if tag = 0#64 then 49 else 24) a m ∧ u.regs.get? .x14 = some tag := by
  let m22 := t
  obtain ⟨l22,sp,arg,dst,src,mem⟩ := h
  have rd : loadWord p m22 (d+48) = tag := (fieldAllocated e z nz (lt.same mem) slot).trans key
  have p22 : m22.regs.get? .x11 = some (d) := arg
  have ok22 : c.readable (d+48) 8 := ⟨rfl,(fieldRead slot).2⟩
  let m23 := advanceRegister c.base 22 m22 .x14 (tag)
  obtain ⟨h22,l23⟩ := l22.load (j:=23) (ptr:=d) (a:=d+48) (word:=tag) e
    (.Regidx 11) (.Regidx 14) 48 .x14 id rfl ok22 (alignRead e ok22) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p22)) rd put14 rfl (by decide) rfl
  have r22 : Recorded c (event c.base 22 (some (d+48,8))) m22 m23 := by
    apply h22.recorded
    change event c.base 22 ((m22.regs.get? .x11).map (fun x => (x + (48#64),8))) = _
    rw [p22]; rfl
  have v23 : m23.regs.get? .x14 = some (tag) := advance_known _ _ _ _ _ (by decide)
  let m24 := go c.base 23 49 m23 (tag = 0#64)
  obtain ⟨h23,l24⟩ := l23.choose (j:=49) (k:=24) e rfl (tag = 0#64)
    (branch23 e l23 v23)
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
  refine ⟨m24,r22 ( r23 ( .done _)),⟨l24,?_,?_,?_,?_,(go_mem _ _ _ _ _).trans mem⟩,?_⟩
  all_goals simp (disch := decide) only [m24,m23,m22,go_other,redirected,proceeded,stored_other,advance_other,store_other,advance_known,sp,arg,dst,src]

theorem writeStart (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    (h : Loop d c p s t 24 a m) (lt : Delta p c.payload (allocated c p s) m)
    {f : Part} {n : Nat} (room : Room c.input d (n+1))
    (key : t.regs.get? .x14 = some f.tag) (len : loadWord p s (d+56) = f.size)
    (fit : c.payload a) :
    ∃ u, Segment c.base c.caller t (writeKey c d a ++ threshold c) u ∧
      Writing d c p s u 28 (a+1) f.size (writeByte p m a (f.tag.truncate 8)) := by
  let m24 := t
  obtain ⟨l24,sp,arg,dst,src,mem⟩ := h
  have ptr24 : m24.regs.get? .x12 = some (a) := dst
  have src24 : m24.regs.get? .x14 = some (f.tag) := key
  let m25 := stored c p 24 m24 a (f.tag.truncate 8)
  obtain ⟨h24,l25⟩ := byteWrite e (j:=25) (v:=f.tag) l24 fit ptr24 (.Regidx 14)
    (reg14 _ _ ((prepare_read (by decide)).trans src24)) rfl rfl nz
  have r24 : Recorded c (event c.base 24 (some (a,1))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr24];simp
  have v25 : m25.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m25,go_other,proceeded,redirected,advance_other,store_other,advance_known,m24,stored_other,dst]
  have add25 := Observed.RISCV64.execute_addi (prepared c.base 25 m25) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v25)) (put12 _ _)
  let m26 := advanceRegister c.base 25 m25 .x12 (a+1)
  obtain ⟨h25,l26⟩ := l25.writeReg (j:=26) e .x12 (a+1) rfl (by decide) rfl add25
  have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
  have same : m26.mem = (writeByte p m a (f.tag.truncate 8)).mem := byte_congr (a:=a) (p:=p) (v:=f.tag.truncate 8) mem
  have rd26 : loadWord p m26 (d+56) = f.size :=
    (fieldAllocated e z nz ((lt.byte fit (f.tag.truncate 8)).same same) room.len).trans len
  have p26 : m26.regs.get? .x11 = some (d) := by
    simp (disch := decide) only [m26,m25,go_other,proceeded,redirected,advance_other,store_other,advance_known,m24,stored_other,arg]
  have ok26 : c.readable (d+56) 8 := ⟨rfl,(fieldRead room.len).2⟩
  let m27 := advanceRegister c.base 26 m26 .x14 (f.size)
  obtain ⟨h26,l27⟩ := l26.load (j:=27) (ptr:=d) (a:=d+56) (word:=f.size) e
    (.Regidx 11) (.Regidx 14) 56 .x14 id rfl ok26 (alignRead e ok26) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p26)) rd26 put14 rfl (by decide) rfl
  have r26 : Recorded c (event c.base 26 (some (d+56,8))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x11).map (fun x => (x + (56#64),8))) = _
    rw [p26]; rfl
  have add27 := Observed.RISCV64.execute_addi (prepared c.base 27 m27) _
    (.Regidx 0) (.Regidx 16) (128) (0) rfl (put16 _ _)
  let m28 := advanceRegister c.base 27 m27 .x16 (128)
  obtain ⟨h27,l28⟩ := l27.writeReg (j:=28) e .x16 (128) rfl (by decide) rfl add27
  have r27 : Recorded c (event c.base 27) m27 m28 := h27.recorded rfl
  refine ⟨m28,r24 ( r25 ( r26 ( r27 ( .done _)))),⟨l28,?_,?_,?_,?_,?_,?_,same⟩⟩
  all_goals simp (disch := decide) only [m28,m27,m26,m25,m24,go_other,redirected,proceeded,stored_other,advance_other,store_other,advance_known,sp,arg,dst,src]

theorem skipRun (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    {w : Word} (h : Writing d c p s t 36 a w m) (lt : Delta p c.payload (allocated c p s) m)
    {f : Part} {n : Nat} (room : Room c.input d (n+1))
    (start : loadWord p s (d+64) = f.offset) (zero : f.offset = 0#64) :
    ∃ u, Segment c.base c.caller t (skipCopy c d) u ∧
      Queued d c p s u a m := by
  let m36 := t
  obtain ⟨l36,sp,arg,dst,src,_,_,mem⟩ := h
  have rd36 : loadWord p m36 (d+64) = f.offset := (fieldAllocated e z nz (lt.same mem) room.off).trans start
  have p36 : m36.regs.get? .x11 = some (d) := arg
  have ok36 : c.readable (d+64) 8 := ⟨rfl,(fieldRead room.off).2⟩
  let m37 := advanceRegister c.base 36 m36 .x14 (f.offset)
  obtain ⟨h36,l37⟩ := l36.load (j:=37) (ptr:=d) (a:=d+64) (word:=f.offset) e
    (.Regidx 11) (.Regidx 14) 64 .x14 id rfl ok36 (alignRead e ok36) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p36)) rd36 put14 rfl (by decide) rfl
  have r36 : Recorded c (event c.base 36 (some (d+64,8))) m36 m37 := by
    apply h36.recorded
    change event c.base 36 ((m36.regs.get? .x11).map (fun x => (x + (64#64),8))) = _
    rw [p36]; rfl
  have v37 : m37.regs.get? .x14 = some (f.offset) := advance_known _ _ _ _ _ (by decide)
  let m38 := redirect c.base 37 47 m37
  have ex := branch37 e l37 v37
  dsimp only at ex
  rw [if_pos zero] at ex
  obtain ⟨h37,l38⟩ := l37.taken e ex
  have r37 : Recorded c (event c.base 37) m37 m38 := h37.recorded rfl
  refine ⟨m38,r36 (r37 (.done _)),⟨l38,?_,?_,?_,?_,mem⟩⟩
  all_goals simp (disch := decide) only [m38,m37,m36,go_other,redirected,proceeded,stored_other,advance_other,store_other,advance_known,sp,arg,dst,src]

theorem prepareRun (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    {w : Word} (h : Writing d c p s t 36 a w m) (lt : Delta p c.payload (allocated c p s) m)
    {f : Part} {n : Nat} (room : Room c.input d (n+1))
    (start : loadWord p s (d+64) = f.offset) (ne : f.offset ≠ 0#64) (len : loadWord p s (d+56) = f.size) :
    ∃ u, Segment c.base c.caller t (prepareCopy c d) u ∧
      Copying d c p s u (c.state+f.offset) a f.size m := by
  let m36 := t
  obtain ⟨l36,sp,arg,dst,src,_,_,mem⟩ := h
  have rd36 : loadWord p m36 (d+64) = f.offset := (fieldAllocated e z nz (lt.same mem) room.off).trans start
  have p36 : m36.regs.get? .x11 = some (d) := arg
  have ok36 : c.readable (d+64) 8 := ⟨rfl,(fieldRead room.off).2⟩
  let m37 := advanceRegister c.base 36 m36 .x14 (f.offset)
  obtain ⟨h36,l37⟩ := l36.load (j:=37) (ptr:=d) (a:=d+64) (word:=f.offset) e
    (.Regidx 11) (.Regidx 14) 64 .x14 id rfl ok36 (alignRead e ok36) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p36)) rd36 put14 rfl (by decide) rfl
  have r36 : Recorded c (event c.base 36 (some (d+64,8))) m36 m37 := by
    apply h36.recorded
    change event c.base 36 ((m36.regs.get? .x11).map (fun x => (x + (64#64),8))) = _
    rw [p36]; rfl
  have v37 : m37.regs.get? .x14 = some (f.offset) := advance_known _ _ _ _ _ (by decide)
  let m38 := proceed c.base 37 m37
  have ex := branch37 e l37 v37
  dsimp only at ex
  rw [if_neg ne] at ex
  obtain ⟨h37,l38⟩ := l37.fall (j:=38) e rfl ex
  have r37 : Recorded c (event c.base 37) m37 m38 := h37.recorded rfl
  have v38 : m38.regs.get? .x14 = some (f.offset) := (proceeded _ _ _ _ (by decide) (by decide)).trans v37
  have base38 : m38.regs.get? .x13 = some (c.state) := by
    simp (disch := decide) only [m38,m37,go_other,proceeded,redirected,advance_other,store_other,advance_known,m36,src]
  have add38 := Observed.RISCV64.execute_add (prepared c.base 38 m38) _
    (.Regidx 14) (.Regidx 13) (.Regidx 14) (c.state) (f.offset)
    (reg13 _ _ ((prepare_read (by decide)).trans base38))
    (reg14 _ _ ((prepare_read (by decide)).trans v38)) (put14 _ _)
  let m39 := advanceRegister c.base 38 m38 .x14 (c.state+f.offset)
  obtain ⟨h38,l39⟩ := l38.writeReg (j:=39) e .x14 (c.state+f.offset) rfl (by decide) rfl add38
  have r38 : Recorded c (event c.base 38) m38 m39 := h38.recorded rfl
  have rd39 : loadWord p m39 (d+56) = f.size :=
    (fieldAllocated e z nz (lt.same (show m39.mem = m.mem from mem)) room.len).trans len
  have p39 : m39.regs.get? .x11 = some (d) := by
    simp (disch := decide) only [m39,m38,m37,go_other,proceeded,redirected,advance_other,store_other,advance_known,m36,arg]
  have ok39 : c.readable (d+56) 8 := ⟨rfl,(fieldRead room.len).2⟩
  let m40 := advanceRegister c.base 39 m39 .x15 (f.size)
  obtain ⟨h39,l40⟩ := l39.load (j:=40) (ptr:=d) (a:=d+56) (word:=f.size) e
    (.Regidx 11) (.Regidx 15) 56 .x15 id rfl ok39 (alignRead e ok39) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p39)) rd39 put15 rfl (by decide) rfl
  have r39 : Recorded c (event c.base 39 (some (d+56,8))) m39 m40 := by
    apply h39.recorded
    change event c.base 39 ((m39.regs.get? .x11).map (fun x => (x + (56#64),8))) = _
    rw [p39]; rfl
  refine ⟨m40,r36 ( r37 ( r38 ( r39 ( .done _)))),⟨l40,?_,?_,?_,?_,?_,?_,mem⟩⟩
  all_goals simp (disch := decide) only [m40,m39,m38,m37,m36,go_other,redirected,proceeded,stored_other,advance_other,store_other,advance_known,sp,arg,dst,src]

theorem nextPart (e : Boundary c p s) (h : Queued d c p s t a m) :
    ∃ u, Segment c.base c.caller t (writeNext c) u ∧ Loop (d+24) c p s u 22 a m := by
  let m47 := t
  obtain ⟨l47,sp,arg,dst,src,mem⟩ := h
  have add47 := Observed.RISCV64.execute_addi (prepared c.base 47 m47) _
    (.Regidx 11) (.Regidx 11) (24) (d) (reg11 _ _ ((prepare_read (by decide)).trans arg)) (put11 _ _)
  let m48 := advanceRegister c.base 47 m47 .x11 (d+24)
  obtain ⟨h47,l48⟩ := l47.writeReg (j:=48) e .x11 (d+24) rfl (by decide) rfl add47
  have r47 : Recorded c (event c.base 47) m47 m48 := h47.recorded rfl
  let m49 := redirect c.base 48 22 m48
  obtain ⟨h48,l49⟩ := l48.taken e (branch48 e l48)
  have r48 : Recorded c (event c.base 48) m48 m49 := h48.recorded rfl
  refine ⟨m49,r47 ( r48 ( .done _)),⟨l49,?_,?_,?_,?_,mem⟩⟩
  all_goals simp (disch := decide) only [m49,m48,m47,go_other,redirected,proceeded,stored_other,advance_other,store_other,advance_known,sp,arg,dst,src]

end Libp2p.GSSendIds.RISCV64
