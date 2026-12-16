import Proofs.GSSendIdsSlices
import Proofs.GSSendIdsRISCV64Lengths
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




theorem fieldRead {a : Word} (h : FieldSlot c.input a) : c.readable a 8 :=
  ⟨rfl,.inr (.inr h)⟩

theorem fieldSpilled (e : Boundary c p s) {a : Word} (h : FieldSlot c.input a) :
    loadWord p (spills c p s) a = loadWord p s a := by
  obtain ⟨i,_,hi,_,rfl⟩ := h
  exact Delta.read e (spillDelta e) (fun _ h => .inr (.inl h))
    (fun _ h => .inr (.inr (argPart e hi h)))
    (fun x h z => e.distinct x (.inr z) (argPart e hi h))

theorem sizePart (e : Boundary c p s) (h : Begun c p s t)
    {n : Word} (slot : FieldSlot c.input (c.input+56)) (len : loadWord p s (c.input+56) = n) :
    ∃ u, Segment c.base c.caller t (lengthStart c c.input) u ∧
      Counting c.input c p s u 9 n (0+n+1) (spills c p s) := by
  let m6 := t
  obtain ⟨l6,state,arg,sp,tot,mem⟩ := h
  have rd : loadWord p m6 (c.input+56) = n := by rw [sameRead p mem,fieldSpilled e slot,len]
  have p6 : m6.regs.get? .x11 = some (c.input) := arg
  have ok6 : c.readable (c.input+56) 8 := ⟨rfl,(fieldRead slot).2⟩
  let m7 := advanceRegister c.base 6 m6 .x12 (n)
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=c.input) (a:=c.input+56) (word:=n) e
    (.Regidx 11) (.Regidx 12) 56 .x12 id rfl ok6 (alignRead e ok6) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p6)) rd put12 rfl (by decide) rfl
  have r6 : Recorded c (event c.base 6 (some (c.input+56,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x11).map (fun x => (x + (56#64),8))) = _
    rw [p6]; rfl
  have v7 : m7.regs.get? .x12 = some (n) := advance_known _ _ _ _ _ (by decide)
  have acc9 : m7.regs.get? .x13 = some (0) := by
    simp (disch := decide) only [m7,go_other,proceeded,redirected,advance_other,store_other,advance_known,m6,tot]
  have add7 := Observed.RISCV64.execute_add (prepared c.base 7 m7) _
    (.Regidx 12) (.Regidx 13) (.Regidx 13) (0) (n)
    (reg13 _ _ ((prepare_read (by decide)).trans acc9))
    (reg12 _ _ ((prepare_read (by decide)).trans v7)) (put13 _ _)
  let m8 := advanceRegister c.base 7 m7 .x13 (0+n)
  obtain ⟨h7,l8⟩ := l7.writeReg (j:=8) e .x13 (0+n) rfl (by decide) rfl add7
  have r7 : Recorded c (event c.base 7) m7 m8 := h7.recorded rfl
  have v8 : m8.regs.get? .x13 = some (0+n) := advance_known _ _ _ _ _ (by decide)
  have add8 := Observed.RISCV64.execute_addi (prepared c.base 8 m8) _
    (.Regidx 13) (.Regidx 13) (1) (0+n) (reg13 _ _ ((prepare_read (by decide)).trans v8)) (put13 _ _)
  let m9 := advanceRegister c.base 8 m8 .x13 (0+n+1)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x13 (0+n+1) rfl (by decide) rfl add8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  refine ⟨m9,r6 ( r7 ( r8 ( .done _))),⟨l9,?_,?_,?_,?_,?_,mem⟩⟩
  all_goals simp (disch := decide) only [m9,m8,m7,m6,go_other,redirected,proceeded,stored_other,advance_other,store_other,advance_known,state,arg,sp,tot]


theorem measureRun (e : Boundary c p s) (h : Begun c p s t) :
    ∃ u, Segment c.base c.caller t (measure c c.input c.q.parts) u ∧
      Counting c.input c p s u 12 0 (rpc c.q).length (spills c p s) := by
  obtain ⟨k,xs,eq,_,_⟩ := e.valid.ordered
  have desc := e.inputs.desc
  have room := startRoom e.valid c.input
  rw [eq] at desc room
  obtain ⟨_,len,_,_⟩ := desc
  obtain ⟨_,p1,h1⟩ := sizePart e h room.len len
  obtain ⟨u,p2,h2⟩ := outerLoop e (GSRpc.encoding (control k xs).size) h1
  simp only [show (0 : Word) = 0#64 from rfl,BitVec.zero_add,firstSize] at h2
  simp only [rpc,payload,eq,measure]
  exact ⟨u,p1.append p2,h2⟩

end Libp2p.GSSendIds.RISCV64
