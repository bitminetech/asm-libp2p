import Proofs.GSSendExtRISCV64Resume
noncomputable section
namespace Libp2p.GSSendExt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 350000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open SeenFind (AtByte)
open GSRpc (emit)
open MsPut.RISCV64 (writeByte)

theorem check (e : Boundary c p s) (z : Reserved c p s) (h : Ready c p s t 11 (allocated c p s)) :
    ∃ u, Segment c.base c.caller t (checkPhase c) u ∧
      Ready c p s u (if place c.q = 0 then 27 else 14) (allocated c p s) ∧
      u.regs.get? .x11 = some c.input ∧ u.regs.get? .x12 = some (place c.q) := by
  let m11 := t
  obtain ⟨l11,sp,mem⟩ := h
  have rd11 : loadWord p m11 (c.frame+16) = c.input := by
    rw [sameRead p mem]; exact (pointers e z).2
  have p11 : m11.regs.get? .x2 = some (c.frame) := sp
  have ok11 : c.readable (c.frame+16) 8 := ⟨rfl,.inl (.inl (.inr (.inr rfl)))⟩
  let m12 := advanceRegister c.base 11 m11 .x11 (c.input)
  obtain ⟨h11,l12⟩ := l11.load (j:=12) (ptr:=c.frame) (a:=c.frame+16) (word:=c.input) e
    (.Regidx 2) (.Regidx 11) 16 .x11 id rfl ok11 (alignRead e ok11) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p11)) rd11 put11 rfl (by decide) rfl
  have r11 : Recorded c (event c.base 11 (some (c.frame+16,8))) m11 m12 := by
    apply h11.recorded
    change event c.base 11 ((m11.regs.get? .x2).map (fun x => (x + (16#64),8))) = _
    rw [p11]; rfl

  have mem12 : m12.mem = (allocated c p s).mem := mem
  have rd12 : loadWord p m12 (c.input+8) = place c.q := by
    rw [sameRead p mem12]; exact z.placeRead
  have p12 : m12.regs.get? .x11 = some (c.input) := advance_known _ _ _ _ _ (by decide)
  have ok12 : c.readable (c.input+8) 8 := ⟨rfl,.inl (.inr (.inl (.inr (.inl rfl))))⟩
  let m13 := advanceRegister c.base 12 m12 .x12 (place c.q)
  obtain ⟨h12,l13⟩ := l12.load (j:=13) (ptr:=c.input) (a:=c.input+8) (word:=place c.q) e
    (.Regidx 11) (.Regidx 12) 8 .x12 id rfl ok12 (alignRead e ok12) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p12)) rd12 put12 rfl (by decide) rfl
  have r12 : Recorded c (event c.base 12 (some (c.input+8,8))) m12 m13 := by
    apply h12.recorded
    change event c.base 12 ((m12.regs.get? .x11).map (fun x => (x + (8#64),8))) = _
    rw [p12]; rfl

  have v13 : m13.regs.get? .x12 = some (place c.q) := advance_known _ _ _ _ _ (by decide)
  let m14 := go c.base 13 27 m13 (place c.q = 0#64)
  obtain ⟨h13,l14⟩ := l13.choose (j:=27) (k:=14) e rfl (place c.q = 0#64)
    (branch13 e l13 v13)
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl

  refine ⟨m14,r11 (r12 (r13 (.done _))),⟨l14,?_,(go_mem _ _ _ _ _).trans mem⟩,?_,?_⟩
  all_goals simp (disch := decide) only [m14,m13,m12,m11,go_other,advance_other,advance_known,sp]

theorem emitDelta {P : Word → Prop} (d : Delta p P s t) (a : Word) (xs : List Byte)
    (fits : ∀ i < xs.length, P (a+word i)) : Delta p P s (emit (writeByte p) a t xs) := by
  induction xs generalizing t a with
  | nil => exact d
  | cons x xs ih =>
    apply ih (d.byte (by simpa [word,GSRpc.word,GSAlloc.word] using fits 0 (by simp)) x)
    intro i hi
    simpa [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc] using fits (1 + i) (by simp; omega)


theorem bytesDelta (e : Boundary c p s) (nz : place c.q ≠ 0) :
    Delta p c.heap.Contains (allocated c p s) (bytes c p s) := by
  apply emitDelta (Delta.refl _ _ _)
  intro i hi
  rw [wire] at hi
  exact payloadPart e nz ⟨i,hi,rfl⟩

theorem bytesPeer (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0) :
    loadWord p (bytes c p s) (c.input+40) = word c.q.push.peer := by
  have arg (x : Word) (h : AtByte (c.input+40) 8 x) := argPart e (i:=40) (by decide) h
  have own (x : Word) (h : AtByte (c.input+40) 8 x) : c.owned x := .inr (.inr (arg x h))
  refine (Delta.read e (bytesDelta e nz) (fun _ w => .inl w) own
    (fun x h w => e.distinct x (.inl w) (arg x h))).trans ?_
  exact (carry e z.delta (fun _ w => .inr (.inl w)) own
    (fun x h w => e.peerSeparate x w h)).trans (peer e)

theorem fillEq (c : Call) (p : Mapping) (s : Machine) :
    filled c p s = storeWord p (bytes c p s) (c.input+8) (word c.q.push.peer) := by
  simp only [filled,fill,bytes,Call.origin]

theorem w8 (c : Call) : c.writable (c.input+8) := .inr (.inl (.inr (.inl rfl)))

theorem pushInputsAt (e : Boundary c p s) (z : Reserved c p s) (en : c.q.enabled ≠ 0) (nz : place c.q ≠ 0) :
    GSPush.Inputs (loadWord p (filled c p s)) c.state c.input c.q.push := by
  apply pushInputs e.valid nz (e.metadata en nz)
  · rw [fillEq]
    have head : ∀ x, AtByte c.input 8 x → c.owned x := fun _ h => .inr (.inr (headPart e h))
    refine (preserved e (w8 c) head ?_ _).trans ?_
    · intro x hx
      apply apart (p:=c.input) (i:=0) (j:=8) (by decide) (by decide) (by decide)
      simpa [word,GSRpc.word,GSAlloc.word] using hx
    exact (Delta.read e (bytesDelta e nz) (fun _ h => .inl h)
      head (fun _ h w => e.distinct _ (.inl w) (headPart e h))).trans z.receipt
  rw [fillEq]
  exact latest e _ (w8 c) _

def modifications (c : Call) (x : Address) := c.heap.Contains x ∨ c.arg.Contains x
theorem filledDelta (e : Boundary c p s) (nz : place c.q ≠ 0) :
    Delta p (modifications c) (allocated c p s) (filled c p s) := by
  rw [fillEq]
  exact Delta.set e ((bytesDelta e nz).widen (fun _ h => .inl h)) (w8 c)
    (fun _ h => .inr (argPart e (i:=8) (by decide) h)) _

theorem fillFull (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0) :
    Delta p c.full s (filled c p s) :=
  (z.full e).chain (filledDelta e nz) (fun _ h => .inl (h.imp_right Or.inr))

end Libp2p.GSSendExt.RISCV64
