import Proofs.PeerARM64Setup
import Proofs.SlotARM64Equal

namespace Libp2p.Peer.ARM64

open Arm64
open Slot.ARM64 (x2 x3)
open MplexHeader (Span Disjoint subspan)

variable [placement : Placement]

omit placement in
private theorem descriptor_nat (s : State) (fits : 80 ≤ s.sp.toNat) :
    (slot s 2).toNat = s.sp.toNat - 64 := by
  change (frame s + 16#64).toNat = _
  rw [BitVec.toNat_add, frame_nat s fits]
  change (s.sp.toNat - 80 + 16) % 2^64 = s.sp.toNat - 64
  have bound := s.sp.isLt
  omega

omit placement in
private theorem descriptor_slot (s : State) (i : Fin 3) :
    slot s 2 + BitVec.ofNat 64 (8 * i.val) = slot s ⟨2 + i.val, by have := i.isLt; omega⟩ := by
  simp only [slot, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  omega

omit placement in
private theorem temporary_nat (s : State) (fits : 80 ≤ s.sp.toNat) :
    (slot s 7).toNat = s.sp.toNat - 24 := by
  change (frame s + 56#64).toNat = _
  rw [BitVec.toNat_add, frame_nat s fits]
  change (s.sp.toNat - 80 + 56) % 2^64 = s.sp.toNat - 24
  have bound := s.sp.isLt
  omega

omit placement in
theorem temporary_in_frame {s : State} {a : Val} (inWord : Span (slot s 7) 8 a) :
    Span (frame s) 80 a :=
  subspan (offset := 56) (by decide) inWord

set_option maxRecDepth 10000 in
theorem leaf_entry {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) :
    Slot.ARM64.Entry (leaf base) (ready base s) extent (slotTable g) := by
  refine
    { valid := valid_slot e.valid
      loaded := spent_leaf e 7
      running := ready_status base s ▸ e.running
      pc := rfl
      stateAligned := e.alignedState
      descriptorAligned := ?_
      handleAligned := e.alignedInput
      outputAligned := ?_
      stateRead := ?_
      descriptor0 := ?_
      descriptor1 := ?_
      descriptor2 := ?_
      descriptorRead := ?_
      handleRead := spent_canRead s 7 _ _ e.inputRead
      outputWrite := (spent_canWrite s 7 _ _).trans (e.stackWrite 7)
      outputSeparate := ?_
      codeSeparate := ?_
      returnOutside := ?_
      stateExtent := e.stateExtent
      descriptorExtent := ?_
      handleExtent := e.inputExtent
      outputExtent := ?_
      stackAligned := ?_ }
  · change (slot s 2).toNat % 8 = 0
    rw [descriptor_nat s e.frameExtent]
    have := e.alignedStack
    have := e.frameExtent
    omega
  · change (slot s 7).toNat % 8 = 0
    rw [temporary_nat s e.frameExtent]
    have := e.alignedStack
    have := e.frameExtent
    omega
  · intro i fit
    exact spent_canRead s 7 _ _ (e.stateRead i fit)
  · change (spent s 7).read64 (slot s 2) = BitVec.ofNat 64 g.start
    rw [spent_word s 2 (by decide)]
    exact e.startWord
  · change (spent s 7).read64 (slot s 2 + 8#64) = BitVec.ofNat 64 g.count
    rw [show slot s 2 + 8#64 = slot s 3 by exact descriptor_slot s 1, spent_word s 3 (by decide)]
    exact e.countWord
  · change (spent s 7).read64 (slot s 2 + 16#64) = 184#64
    rw [show slot s 2 + 16#64 = slot s 4 by exact descriptor_slot s 2, spent_word s 4 (by decide)]
    rfl
  · intro i
    change (spent s 7).canRead (slot s 2 + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [descriptor_slot]
    exact spent_canRead s 7 _ _ (e.stackRead _)
  · rintro a ⟨i, eq⟩
    have outputByte : Span (slot s 7) 8 a := ⟨i.val, i.isLt, eq⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨j, hit⟩
      exact e.stateFrame a ⟨j.val, j.isLt, hit⟩ (temporary_in_frame outputByte)
    · rintro ⟨j, hit⟩
      have fromFrame := subspan (offset := 16) (size := 24) (extent := 56)
        (by decide) (show Span (slot s 2) 24 a from ⟨j.val, j.isLt, hit⟩)
      exact MplexHeader.partition (left := 56) (right := 8)
        (by decide) a fromFrame outputByte
    · rintro ⟨j, hit⟩
      exact e.inputFrame a ⟨j.val, j.isLt, hit⟩ (temporary_in_frame outputByte)
  · intro i j eq
    exact e.calleeFrame _ ⟨j.val, j.isLt, eq⟩
      (temporary_in_frame (show Span (slot s 7) 8 _ from ⟨i.val, i.isLt, rfl⟩))
  · intro i eq
    exact e.resumeOutside ⟨4 * i.val, by have := i.isLt; omega, eq⟩
  · change (slot s 2).toNat + 24 ≤ 2^64
    rw [descriptor_nat s e.frameExtent]
    have := s.sp.isLt
    omega

  · change (slot s 7).toNat + 8 ≤ 2^64
    rw [temporary_nat s e.frameExtent]
    have := s.sp.isLt
    omega
  · change (frame s).toNat % 16 = 0
    rw [frame_nat s e.frameExtent]
    have := e.alignedStack
    have := e.frameExtent
    omega

private theorem handle_ready {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) : Slot.ARM64.handle (ready base s) = handle s :=
  spent_input s 7 e.inputFrame

private theorem indexed_header_ready {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) {offset : Nat} (fits : offset + 8 ≤ extent) :
    Slot.ARM64.headerAt (ready base s) (BitVec.ofNat 64 offset) =
      headerAt s (BitVec.ofNat 64 offset) :=
  ((spent_agree s 7 e.stateFrame).subspan (size := 8) fits).read64

theorem callee_value {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) : Slot.ARM64.result (ready base s) (slotTable g) = rawResult s g := by
  unfold Slot.ARM64.result rawResult
  rw [handle_ready e]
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
  have outEq : (ready base s).readReg64 x3 = slot s 7 := rfl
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
      t.pc = site base 12 ∧ t.sp = frame s ∧ t.status = s.status ∧
      t.readReg64 .x0 = 0 ∧ t.mem = leafMemory s g := by
  obtain ⟨run, zero, resume, sp, status, _, memory, _⟩ := Slot.ARM64.refinement (leaf_entry e)
  have leafRun := leaf_steps run (fun _ event => leaf_trace_mapped event)
  rw [leafTrace_eq e] at leafRun
  refine ⟨append (setup_steps e) leafRun, resume, sp,
    status.trans (ready_status base s), zero, ?_⟩
  rw [memory, Slot.ARM64.referenceMemory, callee_value e]
  rfl

end Libp2p.Peer.ARM64
