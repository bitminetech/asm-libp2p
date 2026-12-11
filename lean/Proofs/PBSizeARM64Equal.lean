import Requirements.PBSizeARM64Equal
import Proofs.PBSizeARM64Locality

namespace Libp2p.PBSize.ARM64

open Arm64
open Libp2p.VarintLength.ARM64
  (ambient applyStateWrites patchState read64_after_write64
    read64_patch write8_perm write64_outside)

theorem image_kept {base : BitVec 64} {s : State} (e : Entry base s) (v : BitVec 64) :
    ImageLoaded base (s.mem.write64 (s.readReg64 .x2) v) := by
  intro i
  obtain ⟨aligned, executable, word⟩ := e.image i
  let addr := sitePC base i
  change s.mem.canExec addr 4 = true at executable
  change s.mem.read32 addr = words[i.val]! at word
  have cell (j : Fin 4) := write64_outside s.mem (s.readReg64 .x2)
    (addr + BitVec.ofNat 64 j.val) v (e.apart.1 i j)
  have h0 : (s.mem.write64 (s.readReg64 .x2) v).cells (addr + 0#64) = s.mem.cells (addr + 0#64) := cell 0
  have h1 : (s.mem.write64 (s.readReg64 .x2) v).cells (addr + 1#64) = s.mem.cells (addr + 1#64) := cell 1
  have h2 : (s.mem.write64 (s.readReg64 .x2) v).cells (addr + 2#64) = s.mem.cells (addr + 2#64) := cell 2
  have h3 : (s.mem.write64 (s.readReg64 .x2) v).cells (addr + 3#64) = s.mem.cells (addr + 3#64) := cell 3
  simp only [BitVec.add_zero] at h0
  refine ⟨aligned, ?_, ?_⟩
  · change (s.mem.write64 (s.readReg64 .x2) v).canExec addr 4 = true
    simpa [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc, h0, h1, h2, h3] using executable
  · change (s.mem.write64 (s.readReg64 .x2) v).read32 addr = _
    simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using word

private theorem write64_perm (m : Memory) (p a : BitVec 64) (v : BitVec 64) :
    (m.write64 p v).perm a = m.perm a := by
  simp only [Memory.write64, write8_perm]

private theorem read64_peers (s : State) (p : BitVec 64) (writes : List (BitVec 64 × BitVec 8))
    (apart : ∀ w ∈ writes, outsideWord p w.1) :
    (applyStateWrites s writes).mem.read64 p = s.mem.read64 p := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyStateWrites (patchState s w.1 w.2) rest).mem.read64 p = _
    rw [ih _ (fun w h => apart w (List.mem_cons_of_mem _ h))]
    exact read64_patch _ _ _ _ (apart w List.mem_cons_self)

private theorem abi_peers {s t : State} (abi : ABI s t) (writes : List (BitVec 64 × BitVec 8)) :
    ABI s (applyStateWrites t writes) := by
  induction writes generalizing t with
  | nil => exact abi
  | cons w rest ih => exact ih (t := patchState t w.1 w.2) abi

private theorem status_peers (t : State) (writes : List (BitVec 64 × BitVec 8)) :
    (applyStateWrites t writes).readReg64 .x0 = t.readReg64 .x0 := by
  induction writes generalizing t with
  | nil => rfl
  | cons w rest ih => exact ih (patchState t w.1 w.2)

private theorem output_peers {s t : State} {n : Nat} (out : Output s t n)
    (writes : List (BitVec 64 × BitVec 8)) (apart : ∀ w ∈ writes, outsideWord (s.readReg64 .x2) w.1) :
    Output s (applyStateWrites t writes) n := by
  unfold Output at *
  rw [status_peers, read64_peers _ _ _ apart]
  exact out

private theorem safe_peer {base : BitVec 64} {s : State} {a : BitVec 64} (peer : Footprint base s a) :
    Safe base (publicTrace s (invocationPath s)) a := by
  refine ⟨fun event _ j => peer.1 event.1 j, ?_⟩
  intro event member address actual
  obtain ⟨site, _, rfl⟩ := List.mem_map.mp member
  change dataAddress s site = some address at actual
  unfold dataAddress at actual
  split at actual
  · cases actual
    exact peer.2.1
  split at actual
  · cases actual
    exact peer.2.2.1
  split at actual
  · cases actual
    exact peer.2.2.2
  · contradiction

private theorem execution {base : BitVec 64} {s : State} (e : Entry base s) :
    ∃ t, Serial base s t ∧ ABI s t ∧
      Output s t (WireLength (fieldInput s) (lengthInput s)) ∧
      (∀ a, outsideWord (s.readReg64 .x2) a → t.mem.cells a = s.mem.cells a) ∧
      ambient t = ambient s ∧ (∀ a, t.mem.perm a = s.mem.perm a) ∧
      StepsUntil (program base) (fun u => u.pc = s.readReg64 .lr) s t := by
  obtain ⟨t, run, pc, active, sp, refines⟩ :=
    invocation e.image e.running e.pc e.readableField e.readableLength e.writable (image_kept e)
  have running : t.status = .Running := active.trans e.running
  have frame := run.keeps running
  have observed := run.observe_invocation running
  have spec : WireLength (fieldInput s) (lengthInput s) = size (fieldInput s) (lengthInput s) := by
    simp only [WireLength, size, List.length_append]
  change (match result (fieldInput s) (lengthInput s) with
    | none => t.readReg64 .x0 = 5 ∧ t.mem = s.mem
    | some word => t.readReg64 .x0 = 0 ∧ t.mem = s.mem.write64 (s.readReg64 .x2) word.toBitVec) at refines
  refine ⟨t, observed, ⟨pc, running, sp, frame.2.1, frame.2.2⟩,
    ?_, ?_, frame.1, ?_, run.first_return e.returnOutside⟩
  · rw [spec]
    unfold Output
    by_cases fits : size (fieldInput s) (lengthInput s) < 2^64
    · simp only [result, if_pos fits] at refines ⊢
      exact ⟨refines.1, by rw [refines.2, read64_after_write64]; rfl⟩
    · simp only [result, if_neg fits] at refines ⊢
      exact ⟨refines.1, by rw [refines.2]⟩
  · intro a apart
    cases out : result (fieldInput s) (lengthInput s) with
    | none => rw [out] at refines; rw [refines.2]
    | some word =>
      rw [out] at refines
      rw [refines.2]
      exact write64_outside _ _ _ _ (fun k => Ne.symm (apart k))
  · intro a
    cases out : result (fieldInput s) (lengthInput s) with
    | none => rw [out] at refines; rw [refines.2]
    | some word => rw [out] at refines; rw [refines.2, write64_perm]

theorem reference : ReferenceClaim := by
  intro base s e
  obtain ⟨t, trace, _, output, _⟩ := execution e
  exact ⟨t, trace, output⟩

theorem abi : ABIClaim := by
  intro base s e
  obtain ⟨t, trace, abi, _⟩ := execution e
  exact ⟨t, trace, abi⟩

theorem memorySafety : MemoryClaim := by
  intro base s e
  obtain ⟨t, trace, _, _, memory, _⟩ := execution e
  exact ⟨t, trace, memory⟩

theorem termination : TerminationClaim := by
  intro base s e
  obtain ⟨t, trace, abi, _, _, _, _, returns⟩ := execution e
  exact ⟨t, trace, returns, abi.1, callPath_bound _ _⟩

theorem concurrency : ConcurrencyClaim := by
  intro base s e slots slotsLength peers
  obtain ⟨t, trace, abi, output, _⟩ := execution e
  have length : slots.length = (publicTrace s (invocationPath s)).length + 1 := by
    simpa only [publicTrace, List.length_map] using slotsLength
  have schedule := Observed.schedule trace slots length (fun w h => safe_peer (peers w h))
  exact ⟨t, _, trace, schedule, rfl, abi_peers abi _, output_peers output _ (fun w h => (peers w h).2.2.2)⟩

theorem public_trace : PublicTraceClaim := by
  intro base s t es et field len inputField inputLength output _
  obtain ⟨a, sa, _⟩ := execution es
  obtain ⟨b, tb, _⟩ := execution et
  refine ⟨a, b, sa, tb, ?_⟩
  unfold invocationPath
  rw [field, len]
  simp only [publicTrace, dataAddress, inputField, inputLength, output]

theorem disclosure : DisclosureClaim := by
  intro base s e
  obtain ⟨t, trace, _, output, memory, ambient, _⟩ := execution e
  exact ⟨t, trace, ambient, output, memory⟩

theorem timing : TimingClaim := ⟨by decide +kernel, termination⟩

theorem effects : EffectsClaim := by
  intro base s e
  obtain ⟨t, trace, _, _, _, ambient, permissions, _⟩ := execution e
  exact ⟨t, trace, ambient, permissions⟩

theorem equal : Discv5.Baseline.Equal requirements :=
  ⟨reference, abi, memorySafety, termination, concurrency, public_trace, disclosure, timing, effects⟩

#print axioms equal

end Libp2p.PBSize.ARM64
