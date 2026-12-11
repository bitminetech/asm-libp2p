import Requirements.TopicTidyRISCV64Equal
import Proofs.TopicTidyRISCV64Path
import Proofs.TopicTidyRISCV64Interleavings
import Reference.TopicTidy

namespace Libp2p.TopicTidy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64
  (patchWord applyPeerWrites view_patch_peer patchWord_byte)
open Libp2p.ShellPollSet.RISCV64 (patchWord_outside)

private theorem return_pc {base stop : Address} {s t : Machine} {trace : List Observation}
    (run : FirstReturn base stop s trace t) : t.regs.get? .PC = some stop := by
  induction run with
  | done _ returned => exact returned
  | next _ _ _ _ _ _ _ _ ih => exact ih

private theorem fetch_injective {x y : Encoding} (same : Encoding.fetchResult x = Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [Encoding.fetchResult]

private theorem deterministic {base stop : Address} {s t : Machine} {trace : List Observation}
    (a : FirstReturn base stop s trace t) {u : Machine} {other : List Observation}
    (b : FirstReturn base stop s other u) : u = t ∧ other = trace := by
  induction a generalizing u other with
  | done _ returned =>
    cases b with
    | done => exact ⟨rfl,rfl⟩
    | next _ notReturned => exact False.elim (notReturned returned)
  | next site beforeReturn member pc fetched decoded retired tail ih =>
    cases b with
    | done _ returned => exact False.elim (beforeReturn returned)
    | next alternate _ _ _ fetched' decoded' retired' tail' =>
      have sameEncoding : site.encoding = alternate.encoding := by
        apply fetch_injective
        exact (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      rw [sameEncoding] at decoded retired
      have sameInstr := (EStateM.Result.ok.inj (decoded.symm.trans decoded')).1
      rw [sameInstr] at retired
      have sameState := (EStateM.Result.ok.inj (retired.symm.trans retired')).2
      cases sameState
      obtain ⟨ret, obs⟩ := ih tail'
      refine ⟨ret, ?_⟩
      rw [obs]
      have offsetPC := Option.some.inj (pc.symm.trans ‹_ = some (base + BitVec.ofNat 64 alternate.offset)›)
      simp only [observe, offsetPC, sameEncoding, List.cons.injEq, and_true]
      have equalScalar : site.scalar = alternate.scalar := by
        have first := scalar_at member
        have second := scalar_at ‹alternate ∈ sites›
        rw [sameEncoding, sameInstr] at first
        generalize alternate.encoding = encoding at first second
        cases encoding with
        | compressed word =>
          exact ExecutionResult.ExecuteAs.inj (Option.some.inj (first.symm.trans second))
        | base word => exact first.symm.trans second
      rw [equalScalar]

private theorem path_bound (base input output : Address) (kind : Bool) :
    (publicTrace base input output kind).length ∈ ([10, 11] : List Nat) := by
  cases kind <;> simp [publicTrace, executionPath]

private theorem data_address {base input output : Address} {kind : Bool}
    {event : Observation} (member : event ∈ publicTrace base input output kind)
    {access : Address × Nat} (known : event.data = some access) :
    Borrowed input access.1 access.2 ∨ access = (output, 8) := by
  obtain ⟨site, _, rfl⟩ := List.mem_map.mp member
  unfold publicEvent at known
  split at known
  · rw [← Option.some.inj known]
    exact Or.inl .flags
  split at known
  · rw [← Option.some.inj known]
    exact Or.inl .peers
  split at known
  · rw [← Option.some.inj known]
    exact Or.inl .mesh
  split at known
  · rw [← Option.some.inj known]
    exact Or.inl .fanout
  split at known
  · exact Or.inr (Option.some.inj known).symm
  · cases known

private theorem output_matched {p : Placement} {s final : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop)
    (memory : final.mem = referenceMemory p s input output) :
    OutputMatches p s final input output := by
  intro i bound
  unfold referenceMemory at memory
  by_cases clears : release p s input
  · have byte := patchWord_byte s (p.physical output) 0 i bound
    rw [if_pos clears] at memory ⊢
    rw [← b.contiguous i bound, ← memory] at byte
    change (final.mem[(p.physical (output + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
    rw [byte]
    simp
  · rw [if_neg clears] at memory ⊢
    exact congrArg (fun mapping => mapping.byteAt (output + BitVec.ofNat 64 i)) (MemStable.view memory)

private theorem output_peers {p : Placement} {s final : Machine} {input output : Address}
    (writes : List (Address × BitVec 8))
    (apart : ∀ w ∈ writes, ∀ i < 8, p.physical (output + BitVec.ofNat 64 i) ≠ w.1)
    (matched : OutputMatches p s final input output) :
    OutputMatches p s (applyPeerWrites final writes) input output := by
  intro i bound
  have bytes : (p.view (applyPeerWrites final writes)).byteAt (output + BitVec.ofNat 64 i) =
      (p.view final).byteAt (output + BitVec.ofNat 64 i) := by
    clear matched
    induction writes generalizing final with
    | nil => rfl
    | cons w rest ih =>
      change (p.view (applyPeerWrites (VarintLength.RISCV64.patchByte final w.1 w.2) rest)).byteAt _ = _
      rw [ih (fun v member => apart v (by simp [member]))]
      exact view_patch_peer p final w.1 _ w.2 (apart w (by simp) i bound)
  exact bytes.trans (matched i bound)

theorem refinement {p : Placement} {s : Machine} {base input output stop : Address}
    (entry : Entry p s base input output stop) :
    ∃ final, ClosedExecution base stop (PeerSafe p base input output stop) s
        (publicTrace base input output (decide (release p s input))) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = referenceMemory p s input output :=
  by
    have same := entry.sameTopic
    subst output
    exact invoke entry.boundary entry.loaded entry.pc entry.inputArg entry.link

theorem observed_steps {p : Placement} {s : Machine} {base input output stop : Address}
    (entry : Entry p s base input output stop) :
    ∃ final, Run p s final base input output stop := by
  obtain ⟨final, run, _, _, _⟩ := refinement entry
  exact ⟨final, run.serial⟩

theorem retires_schedule : ConcurrencyClaim := by
  intro p s base input output stop entry slots size safe
  obtain ⟨serial, run, _, status, memory⟩ := refinement entry
  have closed := run.schedule slots size safe
  refine ⟨serial, run.serial, closed, ?_, ?_, ?_⟩
  · simpa only [applyPeerWrites_regs] using return_pc run.serial
  · simpa only [applyPeerWrites_regs] using status
  · apply output_peers slots.flatten ?_ (output_matched entry.boundary memory)
    intro w member i bound
    rw [entry.boundary.contiguous i bound]
    exact ((safe w member).2.2.2.1 i bound).symm

theorem equal : Equal requirements := by
  constructor
  · intro p s base input output stop entry
    obtain ⟨final, run, _, status, memory⟩ := refinement entry
    exact ⟨final, run.serial, status, memory, output_matched entry.boundary memory⟩
  · intro p s base input output stop entry
    obtain ⟨final, run, stable, _, _⟩ := refinement entry
    exact ⟨final, run.serial, return_pc run.serial, stable.1.registers⟩
  · intro p s base input output stop entry
    obtain ⟨final, run, stable, _, memory⟩ := refinement entry
    refine ⟨final, run.serial, ?_, stable.2, entry.boundary.inputValid, entry.boundary.outputValid, fun event mem addr atData => data_address mem atData⟩
    intro physical apart
    rw [memory]
    unfold referenceMemory
    split
    · exact patchWord_outside _ _ _ _ apart
    · rfl
  · intro p s base input output stop entry
    obtain ⟨final, run, _, _, _⟩ := refinement entry
    exact ⟨final, run.serial, return_pc run.serial, path_bound _ _ _ _,
      fun _ _ => deterministic run.serial⟩
  · exact retires_schedule
  · intro p q s t base input output stop first second sameClass
    obtain ⟨sf, left⟩ := observed_steps first
    obtain ⟨tf, right⟩ := observed_steps second
    exact ⟨sf, tf, left, right, by simp only [sameClass]⟩
  · intro p s base input output stop entry
    obtain ⟨final, run, stable, status, memory⟩ := refinement entry
    exact ⟨final, run.serial, status, memory, stable.1⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro p s base input output stop entry
    obtain ⟨final, run⟩ := observed_steps entry
    exact ⟨final, run, path_bound _ _ _ _⟩
  · intro p s base input output stop entry
    obtain ⟨final, run, stable, _, _⟩ := refinement entry
    exact ⟨final, run.serial, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩

end Libp2p.TopicTidy.RISCV64
