import Proofs.ZeroX86_64Bounds
import Proofs.ZeroX86_64Schedule
import Proofs.ZeroX86_64Frame

namespace Libp2p.Zero.X86_64

open X86
open Libp2p.VarintPut.X86_64 (Observation applyStateWrites)
open Libp2p.VarintLength.X86_64 (ambient)

theorem execution {base : Val} {s : Cpu} {extent : Nat} (e : Entry base s extent) :
    ∃ t, Serial base s t ∧ ABI s t ∧ Result s t ∧
      (valid (descriptor s) = false → t.mem = s.mem) ∧
      BeforeReturn base (returnAddress s) (callSites (descriptor s)).length s t ∧
      dataLog (callSites (descriptor s)) s = callData (descriptor s) s.regs.rdi (destination s) s.regs.rsp := by
  have span : s.regs.rsi.toNat + (descriptor s).extent.toNat ≤ 2^64 := by
    rw [e.matchExtent]
    exact e.stateFit
  have stack : valid (descriptor s) = true → ∀ i < 8, ∀ k < (descriptor s).count.toNat,
      s.regs.rsp + BitVec.ofNat 64 i ≠ destination s + BitVec.ofNat 64 k :=
    fun good _ hi _ hk => disjointStack e good hi hk
  obtain ⟨t, run, accesses, pc, mem, live, retStack, value⟩ :=
    call e.imageLoaded e.live e.pc e.codePC e.canReturn e.codeSeparate stack
  obtain ⟨events, observed⟩ := run.observe pc e.returnOutside
  have serial : Serial base s t := by
    unfold Serial trace
    rw [← observed.events]
    exact observed
  refine ⟨t, serial, ⟨pc, live, retStack, run.saves, run.ambient⟩,
    ⟨?_, mem ▸ output_shadow (fun _ _ => rfl) span⟩,
    fun rejected => by simpa [outputMemory, rejected] using mem, firstReturn run e.returnOutside, accesses⟩
  unfold expected
  rw [value]
  by_cases good : valid (descriptor s) = true
  · have fit := (valid_iff _).mp good
    simp [reference, good, show _ ∧ _ from fit]
  · have bad : ¬ Fits (descriptor s).toJob := fun fit => good ((valid_iff _).mpr fit)
    have rejected : ¬ ((descriptor s).toJob.offset ≤ (descriptor s).toJob.extent ∧
      (descriptor s).toJob.count ≤ (descriptor s).toJob.extent - (descriptor s).toJob.offset) := bad
    simp [reference, good, rejected]

theorem memoryFrame {base : Val} {s t : Cpu} {extent : Nat} (e : Entry base s extent)
    (result : Result s t) (a : Nat) (bound : a < 2^64)
    (away : ¬ Contains (stateRegion s extent) a) :
    bytes t.mem a = bytes s.mem a := by
  have eq := result.2 a bound
  change bytes t.mem a = _ at eq
  rw [eq]
  unfold expected reference
  split
  · rename_i valid
    have range := success_range (job := (descriptor s).toJob) valid
    change (descriptor s).offset.toNat + (descriptor s).count.toNat ≤ (descriptor s).extent.toNat at range
    rw [e.matchExtent] at range
    change overwrite (bytes s.mem) (s.regs.rsi.toNat + (descriptor s).offset.toNat)
      (descriptor s).count.toNat a = _
    unfold overwrite
    split <;> rename_i inside
    · change ¬ (s.regs.rsi.toNat ≤ a ∧ a < s.regs.rsi.toNat + extent) at away
      exfalso
      omega
    · rfl
  · rfl

private theorem eventsLength (sites : List Site) (s : Cpu) :
    (logEvents sites s).length = sites.length := by
  induction sites generalizing s with
  | nil => rfl
  | cons next rest ih => simp only [logEvents, List.length_cons, ih]

private theorem flattenLength (n : Nat) (items : List Site) :
    ((List.replicate n items).flatten).length = n * items.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

set_option linter.unusedSimpArgs false in
theorem callLength (s : Cpu) :
    (trace s).length ≤ 18 + 6 * (descriptor s).count.toNat := by
  unfold trace
  rw [eventsLength]
  unfold callSites validationSites readySites loopSites iteration
  by_cases good : valid (descriptor s) = true <;> simp only [good, if_true, if_false]
  all_goals
    repeat' split
    all_goals simp [flattenLength] <;> omega

private theorem peersShadow {s : Cpu} {initial : Zero.Memory} (seen : Shadow s.mem initial)
    (writes : List Peer) : Shadow (applyStateWrites s writes).mem (PeerBytes initial writes) := by
  induction writes generalizing s initial with
  | nil => exact seen
  | cons w rest ih =>
    apply ih (s := {s with mem := s.mem.write w.1 w.2})
    intro address bound
    let a := BitVec.ofNat 64 address
    have toNat : a.toNat = address := by simp [a, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    change UInt8.ofBitVec ((s.mem.write w.1 w.2).read a) =
      if address = w.1.toNat then UInt8.ofBitVec w.2 else initial address
    by_cases same : a = w.1
    · have eq : address = w.1.toNat := toNat.symm.trans (congrArg BitVec.toNat same)
      simp [eq, same, Mem.read_write_same]
    · have diff : address ≠ w.1.toNat := fun eq =>
        same (BitVec.eq_of_toNat_eq (toNat.trans eq))
      rw [Mem.read_write_ne _ _ _ _ same, if_neg diff]
      exact seen address bound

theorem concurrencyClaim : ConcurrencyClaim := by
  intro base s extent e slots number allowed
  obtain ⟨t, serial, abi, result, _⟩ := execution e
  obtain ⟨u, scheduled, same⟩ := serial.schedule slots number
    (fun w h => (allowed w h).1) (fun w h => (allowed w h).2)
  have shape : u = {t with mem := u.mem} := by
    have unchanged (q : Cpu) (writes : List Peer) (m : Mem) :
        {applyStateWrites q writes with mem := m} = {q with mem := m} := by
      induction writes generalizing q with
      | nil => rfl
      | cons w rest ih =>
        exact ih {q with mem := q.mem.write w.1 w.2}
    exact same.1.trans (unchanged t slots.flatten u.mem)
  refine ⟨u, scheduled, ?_, ?_, ?_⟩
  · unfold ABI Saves ambient at abi ⊢
    rw [shape]
    exact abi
  · rw [shape]
    exact result.1
  · intro a bound
    change UInt8.ofBitVec (u.mem.read (BitVec.ofNat 64 a)) = _
    rw [same.2]
    exact peersShadow result.2 slots.flatten a bound

end Libp2p.Zero.X86_64
