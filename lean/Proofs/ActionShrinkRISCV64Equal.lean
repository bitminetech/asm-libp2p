import Requirements.ActionShrinkRISCV64Equal
import Proofs.ActionShrinkRISCV64Path
import Proofs.ActionShrinkRISCV64Interleavings
import Proofs.ActionShrinkReference

namespace Libp2p.ActionShrink.RISCV64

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

private theorem path_bound (base input action count : Address) :
    (publicTrace base input action count).length = 9 := rfl

private theorem data_address {base input action count : Address}
    {event : Observation} (member : event ∈ publicTrace base input action count)
    {access : Address × Nat} (known : event.data = some access) :
    Borrowed input action count access.1 ∧ access.2 = 8 := by
  obtain ⟨site, _, rfl⟩ := List.mem_map.mp member
  unfold publicEvent at known
  split at known
  · rw [← Option.some.inj known]
    exact ⟨.request, rfl⟩
  split at known
  · rw [← Option.some.inj known]
    exact ⟨.size, rfl⟩
  split at known
  · rw [← Option.some.inj known]
    exact ⟨.count, rfl⟩
  · cases known

private theorem output_matched {p : Placement} {s final : Machine} {base input action count stop : Address}
    (b : Boundary p s base input action count stop)
    (memory : final.mem = referenceMemory p s input action count) :
    OutputMatches p s final input action count := by
  intro half i bound
  let first := patchWord s (p.physical (action)) (resultWord p s input action count 0)
  let next := patchWord first (p.physical (count)) (resultWord p s input action count 1)
  change final.mem = next.mem at memory
  change (final.mem[(p.physical (stateAddr action count half + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  rw [b.bytePlacement half i bound, memory]
  have either : half = 0 ∨ half = 1 := by
    have := half.isLt
    omega
  rcases either with rfl | rfl
  · change (next.mem[(p.physical (action) + BitVec.ofNat 64 i).toNat]?).getD 0 = _
    unfold next
    rw [patchWord_outside _ _ _ _ (b.separateOutput i bound), patchWord_byte _ _ _ i bound]
    rfl
  · exact congrArg (fun x : Option (BitVec 8) => x.getD 0) (patchWord_byte first _ _ i bound)

private theorem output_peers {p : Placement} {s final : Machine} {input action count : Address}
    (writes : List (Address × BitVec 8))
    (apart : ∀ w ∈ writes, ∀ (half : Fin 2) i, i < 8 → p.physical (stateAddr action count half + BitVec.ofNat 64 i) ≠ w.1)
    (matched : OutputMatches p s final input action count) :
    OutputMatches p s (applyPeerWrites final writes) input action count := by
  intro half i bound
  have bytes : (p.view (applyPeerWrites final writes)).byteAt (stateAddr action count half + BitVec.ofNat 64 i) =
      (p.view final).byteAt (stateAddr action count half + BitVec.ofNat 64 i) := by
    clear matched
    induction writes generalizing final with
    | nil => rfl
    | cons w rest ih =>
      change (p.view (applyPeerWrites (VarintLength.RISCV64.patchByte final w.1 w.2) rest)).byteAt _ = _
      rw [ih (fun v member => apart v (by simp [member]))]
      exact view_patch_peer p final w.1 _ w.2 (apart w (by simp) half i bound)
  exact bytes.trans (matched half i bound)

theorem refinement {p : Placement} {s : Machine} {base input action count stop : Address}
    (entry : Entry p s base input action count stop) :
    ∃ final, ClosedExecution base stop (PeerSafe p base input action count stop) s
        (publicTrace base input action count) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = referenceMemory p s input action count :=
  invoke entry.boundary entry.loaded entry.pc entry.inputArg entry.actionArg entry.countArg entry.link

theorem observed_steps {p : Placement} {s : Machine} {base input action count stop : Address}
    (entry : Entry p s base input action count stop) :
    ∃ final, Run p s final base input action count stop := by
  obtain ⟨final, run, _, _, _⟩ := refinement entry
  exact ⟨final, run.serial⟩

theorem retires_schedule : ConcurrencyClaim := by
  intro p s base input action count stop entry slots size safe
  obtain ⟨serial, run, _, status, memory⟩ := refinement entry
  have closed := run.schedule slots size safe
  refine ⟨serial, run.serial, closed, ?_, ?_, ?_⟩
  · simpa only [applyPeerWrites_regs] using return_pc run.serial
  · simpa only [applyPeerWrites_regs] using status
  · apply output_peers slots.flatten ?_ (output_matched entry.boundary memory)
    intro w member half i bound
    rw [entry.boundary.bytePlacement half i bound]
    exact ((safe w member).2.2.2.1 half i bound).symm

theorem equal : Equal requirements := by
  constructor
  · intro p s base input action count stop entry
    obtain ⟨final, run, _, status, memory⟩ := refinement entry
    exact ⟨final, run.serial, status, memory, output_matched entry.boundary memory,
      list_accounting _⟩
  · intro p s base input action count stop entry
    obtain ⟨final, run, stable, _, _⟩ := refinement entry
    exact ⟨final, run.serial, return_pc run.serial, stable.1.registers⟩
  · intro p s base input action count stop entry
    obtain ⟨final, run, stable, _, memory⟩ := refinement entry
    refine ⟨final, run.serial, ?_, stable.2, entry.boundary.inputValid, entry.boundary.actionValid, entry.boundary.countValid, fun event mem addr atData => data_address mem atData⟩
    intro physical apart
    have countApart : ∀ i < 8, physical ≠ p.physical count + BitVec.ofNat 64 i := apart 1
    have actionApart : ∀ i < 8, physical ≠ p.physical action + BitVec.ofNat 64 i := apart 0
    rw [memory, referenceMemory, patchWord_outside _ _ _ _ countApart]
    exact patchWord_outside _ _ _ _ actionApart
  · intro p s base input action count stop entry
    obtain ⟨final, run, _, _, _⟩ := refinement entry
    exact ⟨final, run.serial, return_pc run.serial, path_bound _ _ _ _,
      fun _ _ => deterministic run.serial⟩
  · exact retires_schedule
  · intro p q s t base input action count stop first second
    obtain ⟨sf, left⟩ := observed_steps first
    obtain ⟨tf, right⟩ := observed_steps second
    exact ⟨sf, tf, left, right, rfl⟩
  · intro p s base input action count stop entry
    obtain ⟨final, run, stable, status, memory⟩ := refinement entry
    exact ⟨final, run.serial, status, memory, stable.1⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro p s base input action count stop entry
    obtain ⟨final, run⟩ := observed_steps entry
    exact ⟨final, run, path_bound _ _ _ _⟩
  · intro p s base input action count stop entry
    obtain ⟨final, run, stable, _, _⟩ := refinement entry
    exact ⟨final, run.serial, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩

end Libp2p.ActionShrink.RISCV64
