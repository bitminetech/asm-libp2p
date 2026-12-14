import Proofs.OnSentX86_64Control
import Proofs.SlotReference

namespace Libp2p.OnSent.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)
open VarintLength.X86_64 (ambient)

set_option maxRecDepth 12000
set_option maxHeartbeats 2800000
set_option linter.unusedSimpArgs false

variable {base : Val} {s t v : Cpu} {extent : Nat} {g : Conn.Geometry}

open Conn.X86_64 (traceState)

theorem handle_eq (e : Entry base s extent g) :
    Slot.X86_64.handle (traceState (calleeEntryState base s)) = (request s g).event.connection := by
  have h : Agree (spills base s) s.mem (s.regs.rsi + 16#64) 8 :=
    fun a here => spills_agree base s e.inputFrame a (inputRange s here)
  exact h.readWord

theorem header_eq (e : Entry base s extent g) (h : Val)
    (small : Slot.low32 h < Slot.countWord (Conn.slotTable g)) :
    Slot.X86_64.headerAt (traceState (calleeEntryState base s))
      (Slot.offsetWord (Conn.slotTable g) h) =
      wordsAt s (g.start + Slot.Handle.index h * Conn.stride) := by
  have valid := Conn.valid_slot e.valid
  have index : Slot.Handle.index h < (Conn.slotTable g).count := by
    simpa only [BitVec.lt_def, Slot.low32_nat, Slot.countWord, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Slot.count_lt_word valid)] using small
  have low : Slot.low32 h = BitVec.ofNat 64 (Slot.Handle.index h) := by
    rw [← Slot.low32_nat]
    exact (BitVec.ofNat_toNat 64 (Slot.low32 h)).symm
  rw [Slot.offsetWord, low, (Slot.recordOffset_word _ valid index).1]
  have fit := (Slot.record_range _ valid index).2.2.1
  have same : Agree (spills base s) s.mem (stateWord s (Slot.recordOffset (Conn.slotTable g) (Slot.Handle.index h))) 8 :=
    fun p here => spills_agree base s e.stateFrame p (subspan fit here)
  exact same.readWord

theorem nestedTrace (es : Entry base s extent g) (et : Entry base t extent g) (pub : Public s t g) :
    Conn.X86_64.trace (conn base) (calleeEntryState base s) g =
    Conn.X86_64.trace (conn base) (calleeEntryState base t) g := by
  obtain ⟨node, input, stk, handle, heads⟩ := pub
  have handleSame := (handle_eq es).trans (handle.trans (handle_eq et).symm)
  have sp : stack s = stack t := by rw [stack, stack, stk]
  have out : stackWord s 48 = stackWord t 48 := by simp only [stackWord, frame, stk]
  refine Conn.X86_64.trace_public _ _ _ _ node ?_ out sp handleSame ?_
  · exact congrArg (· + 16#64) input
  intro small
  let h := Slot.X86_64.handle (traceState (calleeEntryState base s))
  have valid := Conn.valid_slot es.valid
  have index : Slot.Handle.index h < (Conn.slotTable g).count := by
    simpa only [BitVec.lt_def, Slot.low32_nat, Slot.countWord, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Slot.count_lt_word valid)] using small
  unfold Slot.X86_64.header
  rw [← handleSame, header_eq es _ small, header_eq et _ small]
  exact heads _ index

theorem publicTrace (es : Entry base s extent g) (et : Entry base t extent g) (pub : Public s t g) :
    fullTrace base s g = fullTrace base t g := by
  have nested := nestedTrace es et pub
  obtain ⟨node, input, stk, handle, heads⟩ := pub
  have offset : lookupOffset s g = lookupOffset t g := by
    unfold lookupOffset Conn.lookup
    rw [handle]
    dsimp only
    split
    · rename_i index
      rw [heads _ index]
    · rfl
  have setup : setupTrace base s = setupTrace base t := by
    simp only [setupTrace, stackWord, frame, stack, stk]
  rw [fullTrace, fullTrace, nested, setup]
  have lookup : Conn.lookup g (wordsAt s) (request s g).event.connection =
      Conn.lookup g (wordsAt t) (request t g).event.connection := offset
  by_cases absent : lookupOffset t g = 0
  · simp only [returnTrace, (reference_miss (offset.trans absent)).1,
      (reference_miss absent).1, stackWord, frame, stk]
  · simp only [returnTrace, reference_hit (slot := lookupOffset t g) lookup absent, reference_hit (slot := lookupOffset t g) (input := request t g) (words := wordsAt t) rfl absent,
      stackWord, frame, stateWord, node, input, stk]
    all_goals rfl

end Libp2p.OnSent.X86_64
