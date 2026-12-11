import Proofs.ZeroARM64Bounds
import Proofs.CopyARM64ScheduledCall

namespace Libp2p.Zero.ARM64

open Arm64
open Libp2p.Copy.ARM64 (Peer)
open Libp2p.VarintLength.ARM64 (applyStateWrites patchState write8_perm)

private theorem entryExtent {base : Address} {s : State} {extent : Nat} (h : Entry base s extent) :
    (s.readReg64 .x1).toNat + (descriptor s).extent.toNat ≤ 2^64 := by
  rw [h.matchExtent]
  exact h.stateFit

private theorem result {base : Address} {s : State} {extent : Nat} (h : Entry base s extent) :
    ∃ t, Serial base s t ∧ ABI s t ∧ Result s t ∧ t.mem = outputMemory s ∧
      StepsUntil (program base) (fun u => u.pc = s.readReg64 .lr) s t := by
  obtain ⟨t, run, returned, memory, status, value⟩ :=
    call h.image h.live h.pc h.descriptorRead h.stateWrite
  have ref := output_shadow (plain := bytes s.mem) (fun _ _ => rfl) (entryExtent h)
  refine ⟨t, run.events, ⟨returned, status.trans h.live, run.preserves⟩,
    ⟨?_, memory ▸ ref⟩, memory, run.first_return h.returnOutside⟩
  unfold expected
  rw [value]
  by_cases good : valid (descriptor s) = true
  · have fits := (valid_iff _).mp good
    simp [reference, good, show _ ∧ _ from fits]
  · have bad : ¬ Fits (descriptor s).toJob := fun fits => good ((valid_iff _).mpr fits)
    have rejected : ¬ ((descriptor s).toJob.offset ≤ (descriptor s).toJob.extent ∧
      (descriptor s).toJob.count ≤ (descriptor s).toJob.extent - (descriptor s).toJob.offset) := bad
    simp [reference, good, rejected]

private theorem unchanged {base : Address} {s t : State} {extent : Nat}
    (h : Entry base s extent) (result : Result s t) (a : Nat) (bound : a < 2^64)
    (away : a < (s.readReg64 .x1).toNat ∨ extent ≤ a - (s.readReg64 .x1).toNat) :
    bytes t.mem a = bytes s.mem a := by
  have eq := result.2 a bound
  change bytes t.mem a = _ at eq
  rw [eq]
  unfold expected reference
  split
  · rename_i valid
    have range := success_range (job := (descriptor s).toJob) valid
    change (descriptor s).offset.toNat + (descriptor s).count.toNat ≤ (descriptor s).extent.toNat at range
    rw [h.matchExtent] at range
    change overwrite (bytes s.mem) ((s.readReg64 .x1).toNat + (descriptor s).offset.toNat)
      (descriptor s).count.toNat a = _
    unfold overwrite
    split <;> rename_i inside
    · exfalso
      omega
    · rfl
  · rfl

private theorem events_length (base : Address) (sites : List Site) (s : State) :
    (events base sites s).length = sites.length := by
  induction sites generalizing s with
  | nil => rfl
  | cons next rest ih => simp only [events, List.length_cons, ih]

private theorem flatten_length (n : Nat) (items : List Site) :
    ((List.replicate n items).flatten).length = n * items.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

set_option linter.unusedSimpArgs false in
private theorem call_length (base : Address) (s : State) :
    (trace base s).length ≤ 16 + 6 * (descriptor s).count.toNat := by
  unfold trace
  rw [events_length]
  unfold callTrace setupSites loopTrace iteration
  by_cases valid : valid (descriptor s) = true <;> simp only [valid, if_true, if_false]
  all_goals
    repeat' split
    all_goals simp [flatten_length] <;> omega

private theorem store_perm (wide : Bool) (m : Arm64.Memory) (dst a : Address) :
    (storeZero wide m dst).perm a = m.perm a := by
  cases wide <;> simp only [storeZero, Bool.false_eq_true, if_false, if_true,
    Arm64.Memory.write64, write8_perm]

private theorem storeMany_perm (wide : Bool) (n : Nat) (m : Arm64.Memory) (dst a : Address) :
    (storeMany wide n m dst).perm a = m.perm a := by
  induction n generalizing m dst with
  | zero => rfl
  | succ n ih => rw [storeMany, ih, store_perm]

private theorem output_perm (s : State) (a : Address) : (outputMemory s).perm a = s.mem.perm a := by
  unfold outputMemory
  dsimp only
  split
  · rw [storeMany_perm, storeMany_perm]
  · rfl

private theorem overlay {s : State} {plain : Zero.Memory} (seen : Shadow s.mem plain)
    (writes : List Peer) : Shadow (applyStateWrites s writes).mem (PeerBytes plain writes) := by
  induction writes generalizing s plain with
  | nil => exact seen
  | cons w rest ih =>
    apply ih (s := patchState s w.1 w.2)
    intro address fit
    have represented : (BitVec.ofNat 64 address).toNat = address := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
    have same : BitVec.ofNat 64 address = w.1 ↔ address = w.1.toNat := by
      rw [← BitVec.toNat_inj, represented]
    by_cases hit : address = w.1.toNat
    · simp [patchState, State.setMem, Arm64.Memory.read8, Arm64.Memory.write8, hit]
    · have apart : BitVec.ofNat 64 address ≠ w.1 := fun e => hit (same.mp e)
      change UInt8.ofNat ((s.mem.write8 w.1 w.2).read8 (BitVec.ofNat 64 address)).toNat = _
      rw [Libp2p.Copy.ARM64.read8_patch _ _ _ _ apart]
      simpa only [if_neg hit] using seen address fit

private theorem overlayFrame (s : State) (writes : List Peer) :
    Preserves s (applyStateWrites s writes) ∧
      (applyStateWrites s writes).pc = s.pc ∧
      (applyStateWrites s writes).regs = s.regs ∧
      (applyStateWrites s writes).status = s.status := by
  induction writes generalizing s with
  | nil => exact ⟨⟨rfl, fun _ _ => rfl⟩, rfl, rfl, rfl⟩
  | cons w tail ih =>
    simpa only [applyStateWrites, List.foldl_cons] using ih (patchState s w.1 w.2)

theorem equal : Discv5.Baseline.Equal requirements where
  reference := by
    intro base s extent h
    obtain ⟨t, run, _, output, memory, _⟩ := result h
    exact ⟨t, run, output, fun rejected => by simpa [outputMemory, rejected] using memory⟩
  abi := by
    intro base s extent h
    obtain ⟨t, run, abi, _⟩ := result h
    exact ⟨t, run, abi⟩
  memorySafety := by
    intro base s extent h
    obtain ⟨t, run, _, output, _⟩ := result h
    exact ⟨t, run, trace_bounds h, unchanged h output⟩
  termination := by
    intro base s extent h
    obtain ⟨t, run, abi, _, _, stops⟩ := result h
    exact ⟨t, run, stops, abi.1, call_length base s⟩
  concurrency := by
    intro base s extent h slots length away
    obtain ⟨t, run, abi, output, _⟩ := result h
    let final := applyStateWrites t slots.flatten
    obtain ⟨kept, pc, regs, status⟩ := overlayFrame t slots.flatten
    have scheduled := run.schedule slots length away
    have frame : Preserves s final :=
      ⟨kept.1.trans abi.2.2.1, fun r hr => (kept.2 r hr).trans (abi.2.2.2 r hr)⟩
    refine ⟨final, scheduled, ⟨pc.trans abi.1, status.trans abi.2.1, frame⟩, ?_,
      overlay output.2 slots.flatten⟩
    change (final.regs.read (0#5)).toNat = _
    rw [show final.regs = t.regs from regs]
    exact output.1
  publicTrace := by
    intro base s t n m hs ht sameJob job state
    obtain ⟨_, serialS, _⟩ := result hs
    obtain ⟨targetT, serialT, _⟩ := result ht
    have shape : callTrace (descriptor s) = callTrace (descriptor t) :=
      congrArg callTrace sameJob
    have observedT : Observed base (callTrace (descriptor t)) (trace base t) t targetT := serialT
    rw [← shape] at observedT
    apply Observed.public serialS observedT
    unfold trace
    rw [call_data hs.image hs.live hs.pc hs.descriptorRead hs.stateWrite,
      call_data ht.image ht.live ht.pc ht.descriptorRead ht.stateWrite, sameJob, job, state]
  disclosure := by
    intro base s extent h
    obtain ⟨t, run, abi, output, _⟩ := result h
    exact ⟨t, run, output, abi.2.2.1⟩
  timing := ⟨by decide +kernel, by
    intro base s extent h
    obtain ⟨t, run, abi, _, _, stops⟩ := result h
    exact ⟨t, run, stops, abi.1, call_length base s⟩⟩
  effects := by
    intro base s extent h
    obtain ⟨t, run, abi, _, memory, _⟩ := result h
    exact ⟨t, run, abi.2.2.1, fun a => by rw [memory, output_perm]⟩

#print axioms equal

end Libp2p.Zero.ARM64
