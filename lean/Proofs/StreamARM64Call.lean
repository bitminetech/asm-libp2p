import Proofs.StreamARM64Setup
import Proofs.SlotARM64Equal

namespace Libp2p.Stream.ARM64

open Arm64
open Slot.ARM64 (x2 x3)
open MplexHeader (Span Disjoint subspan)

variable [placement : Placement]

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
theorem leaf_entry {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) :
    Slot.ARM64.Entry (leaf base) (ready base s) extent (slotTable g) := by
  refine
    { valid := valid_slot e.valid
      loaded := spent_leaf e 5
      running := ready_status base s ▸ e.running
      pc := rfl
      stateAligned := e.alignedState
      descriptorAligned := ?_
      handleAligned := e.alignedInput
      outputAligned := e.alignedOutput
      stateRead := ?_
      descriptor0 := ?_
      descriptor1 := ?_
      descriptor2 := ?_
      descriptorRead := ?_
      handleRead := spent_canRead s 5 _ _ e.inputRead
      outputWrite := (spent_canWrite s 5 _ _).trans e.outputWrite
      outputSeparate := ?_
      codeSeparate := ?_
      returnOutside := ?_
      stateExtent := e.stateExtent
      descriptorExtent := ?_
      handleExtent := e.inputExtent
      outputExtent := e.outputExtent
      stackAligned := ConnHandle.ARM64.stack_aligned s e.alignedStack }
  · change (slot s 2).toNat % 8 = 0
    rw [descriptor_nat s e.frameExtent]
    have := e.alignedStack
    have := e.frameExtent
    omega
  · intro i fit
    exact spent_canRead s 5 _ _ (e.stateRead i fit)
  · change (spent s 5).read64 (slot s 2) = BitVec.ofNat 64 g.start
    rw [spent_word]
    exact e.startWord
  · change (spent s 5).read64 (slot s 2 + 8#64) = BitVec.ofNat 64 g.count
    rw [show slot s 2 + 8#64 = slot s 3 by exact descriptor_slot s 1, spent_word]
    exact e.countWord
  · change (spent s 5).read64 (slot s 2 + 16#64) = 368#64
    rw [show slot s 2 + 16#64 = slot s 4 by exact descriptor_slot s 2, spent_word]
    rfl
  · intro i
    change (spent s 5).canRead (slot s 2 + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [descriptor_slot]
    exact spent_canRead s 5 _ _ (e.stackRead _)
  · rintro a ⟨i, eq⟩
    have outputByte : Span (output s) 8 a := ⟨i.val, i.isLt, eq⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨j, hit⟩
      exact e.outputState a outputByte ⟨j.val, j.isLt, hit⟩
    · rintro ⟨j, hit⟩
      exact e.outputFrame a outputByte (subspan (offset := 16) (by decide) ⟨j.val, j.isLt, hit⟩)
    · rintro ⟨j, hit⟩
      exact e.outputInput a outputByte ⟨j.val, j.isLt, hit⟩
  · intro i j eq
    exact e.outputCallee _ ⟨i.val, i.isLt, rfl⟩ ⟨j.val, j.isLt, eq⟩
  · intro i eq
    exact e.resumeOutside ⟨4 * i.val, by have := i.isLt; omega, eq⟩
  · change (slot s 2).toNat + 24 ≤ 2^64
    rw [descriptor_nat s e.frameExtent]
    have := s.sp.isLt
    omega

private theorem handle_ready {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) : Slot.ARM64.handle (ready base s) = handle s :=
  spent_input s 5 e.inputFrame

private theorem indexed_header_ready {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) {offset : Nat} (fits : offset + 8 ≤ extent) :
    Slot.ARM64.headerAt (ready base s) (BitVec.ofNat 64 offset) =
      headerAt s (BitVec.ofNat 64 offset) :=
  ((spent_agree s 5 e.stateFrame).subspan (size := 8) fits).read64

theorem callee_value {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) : Slot.ARM64.result (ready base s) (slotTable g) = result s g := by
  unfold Slot.ARM64.result result
  rw [handle_ready e, lookup_eq_slot]
  unfold Slot.lookup
  split
  · rename_i indexed
    have inState := (Slot.record_range (slotTable g) (valid_slot e.valid) indexed).2.2.1
    dsimp only
    rw [indexed_header_ready e inState]
  · rfl

private theorem leafPath_eq {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) :
    Slot.ARM64.path (ready base s) (slotTable g) = leafPath s g := by
  unfold Slot.ARM64.path leafPath
  rw [handle_ready e]
  dsimp only
  by_cases inside : Slot.low32 (handle s) < Slot.countWord (slotTable g)
  · obtain ⟨off, fits, _, eq⟩ := Slot.indexed_offset (slotTable g) (valid_slot e.valid) (handle s) inside
    have headEq : Slot.ARM64.header (ready base s) (slotTable g) =
        headerAt s (Slot.offsetWord (slotTable g) (handle s)) := by
      unfold Slot.ARM64.header
      rw [handle_ready e, eq]
      exact indexed_header_ready e fits
    simp only [headEq, inside, ↓reduceIte]
  · simp only [inside, ↓reduceIte]

theorem leafTrace_eq {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) :
    (Slot.ARM64.trace (leaf base) (ready base s) (slotTable g)).map leafAccess =
      leafTrace base s g := by
  have nodeEq : (ready base s).readReg64 .x0 = node s := rfl
  have descEq : (ready base s).readReg64 .x1 = slot s 2 := rfl
  have inpEq : (ready base s).readReg64 x2 = input s := rfl
  have outEq : (ready base s).readReg64 x3 = output s := rfl
  unfold Slot.ARM64.trace leafTrace
  rw [leafPath_eq e, handle_ready e, nodeEq, descEq, inpEq, outEq]

theorem append {base : Val} {a b c : State} {h t : List Access}
    (first : Retires base h a b) (second : Retires base t b c) :
    Retires base (h ++ t) a c := by
  induction first with
  | done => exact second
  | next step _ ih => exact .next step (ih second)

theorem leaf_steps {base : Val} {s t : State} {events : List Slot.ARM64.Access}
    (actual : Slot.ARM64.Retires (leaf base) events s t)
    (mapped : ∀ event ∈ events, Span (leaf base) 76 event.1) :
    Retires base (events.map leafAccess) s t := by
  induction actual with
  | done => exact .done _
  | next step _ ih =>
    exact .next (.callee (mapped _ List.mem_cons_self) step)
      (ih (fun event member => mapped event (List.mem_cons_of_mem _ member)))

private theorem leaf_trace_mapped {base : Val} {s : State} {table : Slot.Table} {event : Slot.ARM64.Access}
    (member : event ∈ Slot.ARM64.trace (leaf base) s table) :
    Span (leaf base) 76 event.1 := by
  obtain ⟨i, atSite, rfl⟩ := List.mem_map.mp member
  have bound : i < 19 := by
    unfold Slot.ARM64.path at atSite
    by_cases index : Slot.low32 (Slot.ARM64.handle s) < Slot.countWord table <;>
      by_cases gen : Slot.low32 (Slot.ARM64.header s table) = Slot.high32 (Slot.ARM64.handle s) <;>
      by_cases live : Slot.high32 (Slot.ARM64.header s table) = 0 <;>
      simp [Slot.ARM64.beforeRange, Slot.ARM64.inRange, Slot.ARM64.generationMatches,
        Slot.ARM64.epilogue, index, gen, live] at atSite <;> omega
  exact ⟨4 * i, by omega, rfl⟩

theorem called {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) :
    let t := Slot.ARM64.finalState (ready base s) (slotTable g)
    Retires base (setupTrace base s ++ leafTrace base s g) s t ∧
      t.pc = site base 11 ∧ t.sp = frame s ∧ t.status = s.status ∧
      t.readReg64 .x0 = 0 ∧ t.mem = finalMemory s g := by
  obtain ⟨run, zero, resume, sp, status, _, memory, _⟩ := Slot.ARM64.refinement (leaf_entry e)
  have leafRun := leaf_steps run (fun _ event => leaf_trace_mapped event)
  rw [leafTrace_eq e] at leafRun
  refine ⟨append (setup_steps e) leafRun, resume, sp,
    status.trans (ready_status base s), zero, ?_⟩
  rw [memory, Slot.ARM64.referenceMemory, callee_value e]
  rfl

end Libp2p.Stream.ARM64
