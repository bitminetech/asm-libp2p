import Proofs.StreamHandleARM64Setup
import Proofs.HandleARM64Equal

namespace Libp2p.StreamHandle.ARM64

open Arm64
open Handle.ARM64 (x2 x3)
open MplexHeader (Span Disjoint subspan)

variable [placement : Placement]

def ready (base : Val) (s : State) : State := setupState base s 12

omit placement in
private theorem frame_nat (s : State) (fits : 48 ≤ s.sp.toNat) :
    (frame s).toNat = s.sp.toNat - 48 := by
  change (s.sp + 18446744073709551568#64).toNat = _
  rw [BitVec.toNat_add]
  change (s.sp.toNat + 18446744073709551568) % 2^64 = s.sp.toNat - 48
  have bound := s.sp.isLt
  omega

omit placement in
private theorem descriptor_nat (s : State) (fits : 48 ≤ s.sp.toNat) :
    (slot s 2).toNat = s.sp.toNat - 32 := by
  change (frame s + 16#64).toNat = _
  rw [BitVec.toNat_add, frame_nat s fits]
  change (s.sp.toNat - 48 + 16) % 2^64 = s.sp.toNat - 32
  have bound := s.sp.isLt
  omega

omit placement in
private theorem descriptor_slot (s : State) (i : Fin 3) :
    slot s 2 + BitVec.ofNat 64 (8 * i.val) = slot s ⟨2 + i.val, by have := i.isLt; omega⟩ := by
  simp only [slot, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  omega

set_option maxRecDepth 10000 in
theorem leaf_entry {base : Val} {s : State} {extent : Nat} {pick : Selection extent}
    (entry : Entry base s extent pick) :
    Handle.ARM64.Entry (leaf base) (ready base s) extent (leafSelection pick) := by
  refine
    { loaded := spent_leaf entry 5
      running := (setup_status base s 12).trans entry.running
      pc := rfl
      stateAligned := entry.alignedState
      descriptorAligned := ?_
      outputAligned := entry.alignedOutput
      stateRead := ?_
      descriptor0 := ?_
      descriptor1 := ?_
      descriptor2 := ?_
      descriptorRead := ?_
      outputWrite := ?_
      outputSeparate := ?_
      codeSeparate := ?_
      returnOutside := ?_
      stateExtent := entry.stateExtent
      descriptorExtent := ?_
      outputExtent := entry.outputExtent
      stackAligned := stack_aligned s entry.alignedStack }
  · change (slot s 2).toNat % 8 = 0
    rw [descriptor_nat s entry.frameExtent]
    have := entry.alignedStack
    have := entry.frameExtent
    omega
  · intro i fit
    exact spent_canRead s 5 _ _ (entry.stateRead i fit)
  · change (spent s 5).read64 (slot s 2) = inputOffset pick
    rw [spent_word]
    exact entry.offsetWord
  · change (spent s 5).read64 (slot s 2 + 8#64) = BitVec.ofNat 64 pick.table.start
    rw [show slot s 2 + 8#64 = slot s 3 by
      exact descriptor_slot s 1, spent_word]
    exact entry.tableWord
  · change (spent s 5).read64 (slot s 2 + 16#64) =
      BitVec.ofNat 64 (Handle.scale pick.table.kind)
    rw [show slot s 2 + 16#64 = slot s 4 by
      exact descriptor_slot s 2, spent_word]
    exact (leaf_offset_scale pick).symm
  · intro i
    change (spent s 5).canRead (slot s 2 + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [descriptor_slot]
    exact spent_canRead s 5 _ _ (entry.stackRead _)
  · exact (spent_canWrite s 5 _ _).trans entry.outputWrite
  · rintro a ⟨i, eq⟩
    have outputByte : Span (output s) 8 a := ⟨i.val, i.isLt, eq⟩
    constructor
    · rintro ⟨j, hit⟩
      exact entry.outputState a outputByte ⟨j.val, j.isLt, hit⟩
    · rintro ⟨j, hit⟩
      exact entry.outputFrame a outputByte (subspan (offset := 16) (by decide)
        ⟨j.val, j.isLt, hit⟩)
  · intro i j eq
    exact entry.outputCallee _ ⟨i.val, i.isLt, rfl⟩ ⟨j.val, j.isLt, eq⟩
  · intro i eq
    exact entry.resumeOutside ⟨4 * i.val, by have := i.isLt; omega, eq⟩
  · change (slot s 2).toNat + 24 ≤ 2^64
    rw [descriptor_nat s entry.frameExtent]
    have := s.sp.isLt
    omega

theorem callee_value {base : Val} {s : State} {extent : Nat} {pick : Selection extent}
    (entry : Entry base s extent pick) :
    Handle.ARM64.result (ready base s) (leafSelection pick) = result s pick := by
  change Handle.expected (leafSelection pick)
    (((spent s 5).read64 (node s + inputOffset pick)).setWidth 32) = _
  have fit := (Libp2p.Slot.record_range pick.table pick.valid pick.inside).2.2.1
  have frame := (spent_agree s 5 entry.stateFrame).subspan (size := 8) fit
  rw [show (spent s 5).read64 (node s + inputOffset pick) =
    s.mem.read64 (node s + inputOffset pick) from frame.read64, leaf_reference]
  rfl

theorem append {base : Val} {a b c : State} {h t : List Access}
    (first : Retires base h a b) (second : Retires base t b c) :
    Retires base (h ++ t) a c := by
  induction first with
  | done => exact second
  | next step _ ih => exact .next step (ih second)

theorem leaf_steps {base : Val} {s t : State} {events : List Handle.ARM64.Access}
    (actual : Handle.ARM64.Retires (leaf base) events s t)
    (mapped : ∀ event ∈ events, Span (leaf base) 44 event.1) :
    Retires base (events.map leafAccess) s t := by
  induction actual with
  | done => exact .done _
  | next step _ ih =>
    exact .next (.callee (mapped _ List.mem_cons_self) step)
      (ih (fun event member => mapped event (List.mem_cons_of_mem _ member)))

theorem leaf_trace_mapped {base : Val} {s : State} {pick : Handle.Selection extent}
    {event : Handle.ARM64.Access} (member : event ∈ Handle.ARM64.trace (leaf base) s pick) :
    Span (leaf base) 44 event.1 := by
  obtain ⟨i, active, rfl⟩ := List.mem_map.mp member
  have bound := List.mem_range.mp active
  exact ⟨4 * i, by omega, rfl⟩

set_option maxRecDepth 10000 in
theorem called {base : Val} {s : State} {extent : Nat} {pick : Selection extent}
    (entry : Entry base s extent pick) :
    let t := Handle.ARM64.finalState (ready base s)
    Retires base (setupTrace base s ++ (Handle.ARM64.trace (leaf base) (ready base s)
      (leafSelection pick)).map leafAccess) s t ∧
    t.pc = site base 12 ∧ t.sp = frame s ∧ t.status = s.status ∧
    t.readReg64 .x0 = 0 ∧ t.mem = (spent s 5).write64 (output s) (result s pick) := by
  obtain ⟨run, ok, returned, sp, status, _, mem, _⟩ := Handle.ARM64.refinement (leaf_entry entry)
  refine ⟨append (setup_steps entry) (leaf_steps run (fun _ mem => leaf_trace_mapped mem)), returned, sp, status.trans (setup_status base s 12), ok, ?_⟩
  rw [mem, Handle.ARM64.referenceMemory, callee_value entry]
  rfl

private theorem ready_ports (base : Val) (s : State) :
    node (ready base s) = node s ∧ input (ready base s) = slot s 2 ∧
      output (ready base s) = output s := ⟨rfl, rfl, rfl⟩

theorem leafTrace_eq (base : Val) (s : State) (pick : Selection extent) :
    Handle.ARM64.trace (leaf base) (ready base s) (leafSelection pick) =
      (List.range 11).map
        (Handle.ARM64.eventAt (leaf base) (node s) (slot s 2) (output s) (inputOffset pick)) := by
  obtain ⟨arg0, arg1, arg2⟩ := ready_ports base s
  change (List.range 11).map
    (Handle.ARM64.eventAt (leaf base) (node (ready base s)) (input (ready base s))
      (output (ready base s)) (inputOffset pick)) = _
  rw [arg0, arg1, arg2]

end Libp2p.StreamHandle.ARM64
