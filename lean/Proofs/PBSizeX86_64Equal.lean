import Requirements.PBSizeX86_64Equal
import Proofs.PBSizeX86_64Locality
import X86.Effects

namespace Libp2p.PBSize.X86_64

open X86
open Libp2p.VarintLength.X86_64 (ambient applyStateWrites StateEq may_readN writeN_outside)

private theorem length_loop (first : Bool) (n : Nat) : (loopPath first n).length = 5 * n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have width : (loopSites first).length = 5 := by cases first <;> decide
    simp only [loopPath, List.replicate_succ, List.flatten_cons, List.length_append, width] at ih ⊢
    omega

private theorem path_bound (field length : UInt64) : (callPath field length).length ≤ 105 := by
  have count := overhead_bound field length
  have k := VarintLength.reference_pos (key field)
  have l := VarintLength.reference_pos length
  have terminal : (finishPath (decide (2^64 ≤ size field length))).length ≤ 5 := by
    unfold finishPath
    split <;> decide
  simp only [callPath, List.length_append, List.length_cons, List.length_nil, length_loop]
  omega

private theorem observation_count (regs : Regs) (sites : List (Fin 23)) :
    (publicTrace regs sites).length = sites.length := by
  induction sites generalizing regs with
  | nil => rfl
  | cons i sites ih => simp [publicTrace, ih]

private theorem store_safe {base : Val} {s : Cpu} (e : Entry base s) (v : Val) :
    let saved := s.mem.writeSize .q s.regs.rdx v
    ImageLoaded base saved ∧ saved.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  dsimp only
  refine ⟨?_, ?_⟩
  · unfold ImageLoaded
    rw [← e.resident]
    unfold memoryImage
    apply List.map_congr_left
    intro i member
    apply congrArg UInt8.ofBitVec
    exact writeN_outside _ _ _ _ _ (fun j within => (e.disjoint j within).1 i (List.mem_range.mp member))
  · apply may_readN
    intro i member
    exact writeN_outside _ _ _ _ _ (fun j within => (e.disjoint j within).2.2.2 i member)

private theorem register_peers (s : Cpu) (writes : Writes) (view : Cpu → α)
    (invariant : ∀ (s : Cpu) (w : Val × BitVec 8), view {s with mem := s.mem.write w.1 w.2} = view s) :
    view (applyStateWrites s writes) = view s := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih => exact (ih _).trans (invariant s w)

private theorem read_peers (s : Cpu) (writes : Writes) (a : Val)
    (safe : ∀ w ∈ writes, a ≠ w.1) : (applyStateWrites s writes).mem.read a = s.mem.read a := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    exact (ih {s with mem := s.mem.write w.1 w.2} (fun w h => safe w (List.mem_cons_of_mem _ h))).trans
      (Mem.read_write_ne _ _ _ _ (safe w List.mem_cons_self))

private theorem output_peers {s t final : Cpu} {n : Nat} (out : Output s t n) (writes : Writes)
    (frame : StateEq (applyStateWrites t writes) final)
    (apart : ∀ w ∈ writes, Outside s.regs.rdx 8 w.1) : Output s final n := by
  have regs : final.regs = t.regs :=
    (congrArg Cpu.regs frame.1).trans (register_peers t writes Cpu.regs (by intros; rfl))
  have read : final.mem.readSize .q s.regs.rdx = t.mem.readSize .q s.regs.rdx := by
    apply may_readN
    intro i bound
    rw [frame.2]
    exact read_peers t writes _ (fun w h => apart w h i bound)
  unfold Output at *
  rw [regs, read]
  exact out

private theorem abi_peers {s t final : Cpu} (abi : ABI s t) (writes : Writes)
    (frame : StateEq (applyStateWrites t writes) final) : ABI s final := by
  have regs : final.regs = t.regs :=
    (congrArg Cpu.regs frame.1).trans (register_peers t writes Cpu.regs (by intros; rfl))
  have ip : final.rip = t.rip :=
    (congrArg Cpu.rip frame.1).trans (register_peers t writes Cpu.rip (by intros; rfl))
  have ms : final.ms = t.ms :=
    (congrArg Cpu.ms frame.1).trans (register_peers t writes Cpu.ms (by intros; rfl))
  unfold ABI at *
  rw [regs, ip, ms]
  exact abi

private theorem execution {base : Val} {s : Cpu} (e : Entry base s) :
    ∃ t, Serial base s t ∧ ABI s t ∧
      Output s t (WireLength (fieldInput s) (lengthInput s)) ∧
      (∀ a, Outside s.regs.rdx 8 a → t.mem.read a = s.mem.read a) ∧
      ambient t = ambient s ∧
      FirstReturn base (returnAddress s) (invocationPath s) s t := by
  obtain ⟨t, run, ip, active, rsp, status, memory⟩ := invocation e.resident e.running e.pc
    (e.branchCanonical 22 (by decide)) (e.branchCanonical 40 (by decide))
    (e.branchCanonical 58 (by decide)) (e.branchCanonical 69 (by decide))
    e.returnCanonical (store_safe e)
  have frame := run.frame active
  have observed := run.observe active
  have spec : WireLength (fieldInput s) (lengthInput s) = size (fieldInput s) (lengthInput s) := by
    simp only [WireLength, size, List.length_append]
  change t.regs.rax = sizeStatus (fieldInput s) (lengthInput s) at status
  change t.mem = (match result (fieldInput s) (lengthInput s) with
    | none => s.mem
    | some word => s.mem.writeSize .q s.regs.rdx word.toBitVec) at memory
  refine ⟨t, observed, ⟨ip, active, rsp, frame.2⟩, ?_, ?_, frame.1, run.first_return e.returnOutside ip⟩
  · rw [spec]
    unfold Output
    by_cases fits : size (fieldInput s) (lengthInput s) < 2^64
    · simp only [sizeStatus, result, if_pos fits] at status memory ⊢
      exact ⟨status, by rw [memory, readSize_writeSize_q]; rfl⟩
    · simp only [sizeStatus, result, if_neg fits] at status memory ⊢
      exact ⟨status, by rw [memory]⟩
  · intro a apart
    cases chosen : result (fieldInput s) (lengthInput s) with
    | none => rw [chosen] at memory; rw [memory]
    | some word =>
      rw [chosen] at memory
      rw [memory]
      exact writeN_outside _ _ _ _ _ (fun i h => (apart i h).symm)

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
  obtain ⟨t, trace, _, _, _, _, returns⟩ := execution e
  exact ⟨t, trace, returns, path_bound _ _⟩

theorem concurrency : ConcurrencyClaim := by
  intro base s e slots slotsLength peers
  obtain ⟨t, trace, abi, output, _⟩ := execution e
  have length : slots.length = (X86_64.trace s).length + 1 := by
    simpa only [X86_64.trace, observation_count] using slotsLength
  obtain ⟨final, scheduled, same⟩ := trace.schedule slots length (fun w h => (peers w h).1)
  exact ⟨t, final, trace, scheduled, same, abi_peers abi _ same,
    output_peers output _ same (fun w h => (peers w h).2)⟩

theorem public_trace : PublicTraceClaim := by
  intro base s t es et field len regs _
  obtain ⟨a, sa, _⟩ := execution es
  obtain ⟨b, tb, _⟩ := execution et
  exact ⟨a, b, sa, tb, by simp only [trace, invocationPath, field, len, regs]⟩

theorem disclosure : DisclosureClaim := by
  intro base s e
  obtain ⟨t, trace, _, output, memory, ambient, _⟩ := execution e
  exact ⟨t, trace, ambient, output, memory⟩

theorem timing : TimingClaim := ⟨by decide +kernel, termination⟩

theorem effects : EffectsClaim := by
  intro base s e
  obtain ⟨t, trace, _, _, _, ambient, _⟩ := execution e
  exact ⟨t, trace, ambient⟩

theorem equal : Discv5.Baseline.Equal requirements :=
  ⟨reference, abi, memorySafety, termination, concurrency, public_trace, disclosure, timing, effects⟩

#print axioms equal

end Libp2p.PBSize.X86_64
