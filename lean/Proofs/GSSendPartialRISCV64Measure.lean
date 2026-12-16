import Proofs.GSSendPartialSlices
import Proofs.GSSendPartialRISCV64Lengths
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




theorem fieldRead {a : Word} (h : FieldSlot c.input a) : c.readable a 8 :=
  ⟨rfl,.inr (.inr h)⟩

theorem fieldSpilled (e : Boundary c p s) {a : Word} (h : FieldSlot c.input a) :
    loadWord p (spills c p s) a = loadWord p s a := by
  obtain ⟨i,_,hi,_,rfl⟩ := h
  exact Delta.read e (spillDelta e) (fun _ h => .inr (.inl h))
    (fun _ h => .inr (.inr (argPart e hi h)))
    (fun x h z => e.distinct x (.inr z) (argPart e hi h))

variable {d old acc : Word}

theorem sizeTag (e : Boundary c p s) (h : Counting d c p s t 6 old acc (spills c p s))
    {tag : Word} (slot : FieldSlot c.input (d+48)) (key : loadWord p s (d+48) = tag) :
    ∃ u, Segment c.base c.caller t (sizeKey c d) u ∧
      Counting d c p s u (if tag = 0#64 then 16 else 8) tag acc (spills c p s) := by
  let m6 := t
  obtain ⟨l6,state,arg,sp,_,tot,mem⟩ := h
  have rd : loadWord p m6 (d+48) = tag := by rw [sameRead p mem,fieldSpilled e slot,key]
  have p6 : m6.regs.get? .x11 = some (d) := arg
  have ok6 : c.readable (d+48) 8 := ⟨rfl,(fieldRead slot).2⟩
  let m7 := advanceRegister c.base 6 m6 .x12 (tag)
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=d) (a:=d+48) (word:=tag) e
    (.Regidx 11) (.Regidx 12) 48 .x12 id rfl ok6 (alignRead e ok6) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p6)) rd put12 rfl (by decide) rfl
  have r6 : Recorded c (event c.base 6 (some (d+48,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x11).map (fun x => (x + (48#64),8))) = _
    rw [p6]; rfl
  have v7 : m7.regs.get? .x12 = some (tag) := advance_known _ _ _ _ _ (by decide)
  let m8 := go c.base 7 16 m7 (tag = 0#64)
  obtain ⟨h7,l8⟩ := l7.choose (j:=16) (k:=8) e rfl (tag = 0#64)
    (branch7 e l7 v7)
  have r7 : Recorded c (event c.base 7) m7 m8 := h7.recorded rfl
  refine ⟨m8,r6 ( r7 ( .done _)),⟨l8,?_,?_,?_,?_,?_,(go_mem _ _ _ _ _).trans mem⟩⟩
  all_goals simp (disch := decide) only [m8,m7,m6,go_other,redirected,proceeded,stored_other,advance_other,store_other,advance_known,state,arg,sp,tot]

theorem sizePart (e : Boundary c p s) (h : Counting d c p s t 8 old acc (spills c p s))
    {n : Word} (slot : FieldSlot c.input (d+56)) (len : loadWord p s (d+56) = n) :
    ∃ u, Segment c.base c.caller t (lengthStart c d) u ∧
      Counting d c p s u 11 n (acc+n+1) (spills c p s) := by
  let m8 := t
  obtain ⟨l8,state,arg,sp,_,tot,mem⟩ := h
  have rd : loadWord p m8 (d+56) = n := by rw [sameRead p mem,fieldSpilled e slot,len]
  have p8 : m8.regs.get? .x11 = some (d) := arg
  have ok8 : c.readable (d+56) 8 := ⟨rfl,(fieldRead slot).2⟩
  let m9 := advanceRegister c.base 8 m8 .x12 (n)
  obtain ⟨h8,l9⟩ := l8.load (j:=9) (ptr:=d) (a:=d+56) (word:=n) e
    (.Regidx 11) (.Regidx 12) 56 .x12 id rfl ok8 (alignRead e ok8) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p8)) rd put12 rfl (by decide) rfl
  have r8 : Recorded c (event c.base 8 (some (d+56,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 8 ((m8.regs.get? .x11).map (fun x => (x + (56#64),8))) = _
    rw [p8]; rfl
  have v9 : m9.regs.get? .x12 = some (n) := advance_known _ _ _ _ _ (by decide)
  have acc9 : m9.regs.get? .x13 = some (acc) := by
    simp (disch := decide) only [m9,go_other,proceeded,redirected,advance_other,store_other,advance_known,m8,tot]
  have add9 := Observed.RISCV64.execute_add (prepared c.base 9 m9) _
    (.Regidx 12) (.Regidx 13) (.Regidx 13) (acc) (n)
    (reg13 _ _ ((prepare_read (by decide)).trans acc9))
    (reg12 _ _ ((prepare_read (by decide)).trans v9)) (put13 _ _)
  let m10 := advanceRegister c.base 9 m9 .x13 (acc+n)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x13 (acc+n) rfl (by decide) rfl add9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  have v10 : m10.regs.get? .x13 = some (acc+n) := advance_known _ _ _ _ _ (by decide)
  have add10 := Observed.RISCV64.execute_addi (prepared c.base 10 m10) _
    (.Regidx 13) (.Regidx 13) (1) (acc+n) (reg13 _ _ ((prepare_read (by decide)).trans v10)) (put13 _ _)
  let m11 := advanceRegister c.base 10 m10 .x13 (acc+n+1)
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x13 (acc+n+1) rfl (by decide) rfl add10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  refine ⟨m11,r8 ( r9 ( r10 ( .done _))),⟨l11,?_,?_,?_,?_,?_,mem⟩⟩
  all_goals simp (disch := decide) only [m11,m10,m9,m8,go_other,redirected,proceeded,stored_other,advance_other,store_other,advance_known,state,arg,sp,tot]

theorem sizeContinue (e : Boundary c p s) (h : Counting d c p s t 14 0 acc (spills c p s)) :
    ∃ u, Segment c.base c.caller t (sizeNext c) u ∧
      Counting (d+24) c p s u 6 0 acc (spills c p s) := by
  let m14 := t
  obtain ⟨l14,state,arg,sp,xreg,tot,mem⟩ := h
  have add14 := Observed.RISCV64.execute_addi (prepared c.base 14 m14) _
    (.Regidx 11) (.Regidx 11) (24) (d) (reg11 _ _ ((prepare_read (by decide)).trans arg)) (put11 _ _)
  let m15 := advanceRegister c.base 14 m14 .x11 (d+24)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x11 (d+24) rfl (by decide) rfl add14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  let m16 := redirect c.base 15 6 m15
  obtain ⟨h15,l16⟩ := l15.taken e (branch15 e l15)
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  refine ⟨m16,r14 ( r15 ( .done _)),⟨l16,?_,?_,?_,?_,?_,mem⟩⟩
  all_goals simp (disch := decide) only [m16,m15,m14,go_other,redirected,proceeded,stored_other,advance_other,store_other,advance_known,state,arg,sp,tot,xreg]

theorem measureRun (e : Boundary c p s) (fs : List Part)
    (h : Counting d c p s t 6 old acc (spills c p s))
    (room : Room c.input d fs.length) (desc : Descriptors (loadWord p s) d fs) :
    ∃ u d', Segment c.base c.caller t (measure c d fs) u ∧
      Counting d' c p s u 16 0 (acc + word (pack fs).length) (spills c p s) := by
  induction fs generalizing d old acc t with
  | nil =>
    obtain ⟨u,path,j⟩ := sizeTag e h room.key (tag:=0) desc
    exact ⟨u,d,path,by simpa [pack,word,GSRpc.word,GSAlloc.word] using j⟩
  | cons f fs ih =>
    obtain ⟨key,len,_,ds⟩ := desc
    obtain ⟨_,p0,h0⟩ := sizeTag e h room.key key
    rw [if_neg (show f.tag ≠ 0#64 from tagNZ f)] at h0
    obtain ⟨_,p1,h1⟩ := sizePart e h0 room.len len
    obtain ⟨_,p2,h2⟩ := outerLoop e (GSRpc.encoding f.size) h1
    obtain ⟨_,p3,h3⟩ := sizeContinue e h2
    obtain ⟨u,d',p4,h4⟩ := ih h3 room.next ds
    rw [addSize] at h4
    exact ⟨u,d',(((p0.append p1).append p2).append p3).append p4,h4⟩

end Libp2p.GSSendPartial.RISCV64
