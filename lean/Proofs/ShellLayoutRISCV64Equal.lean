import Requirements.ShellLayoutRISCV64Equal
import Proofs.ShellLayoutRISCV64Path
import Proofs.ShellLayoutRISCV64Interleavings

namespace Libp2p.ShellLayout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64
  (patchWord applyPeerWrites view_patch_peer patchWord_byte)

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

private theorem path_bound (params : Params) (base input output : Address) :
    (publicTrace base input output params).length ≤ 27 := by
  unfold publicTrace executionPath
  rw [List.length_map]
  split <;> (try split) <;> (try split) <;> (try split) <;> decide

private theorem data_address {base input output : Address} {params : Params} {event : Observation}
    (member : event ∈ publicTrace base input output params) {a : Address}
    (known : event.data = some a) : a = input ∨ a = input + 8#64 ∨ ∃ k : Fin 6, a = fieldAt output k := by
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp member
  unfold publicEvent at known
  split at known
  · exact Or.inl (Option.some.inj known).symm
  · split at known
    · exact Or.inr (Or.inl (Option.some.inj known).symm)
    · apply Or.inr
      apply Or.inr
      split at known
      · exact ⟨0, by simpa [fieldAt] using (Option.some.inj known).symm⟩
      split at known
      · exact ⟨1, by simpa [fieldAt] using (Option.some.inj known).symm⟩
      split at known
      · exact ⟨2, by simpa [fieldAt] using (Option.some.inj known).symm⟩
      split at known
      · exact ⟨3, by simpa [fieldAt] using (Option.some.inj known).symm⟩
      split at known
      · exact ⟨4, by simpa [fieldAt] using (Option.some.inj known).symm⟩
      split at known
      · exact ⟨5, by simpa [fieldAt] using (Option.some.inj known).symm⟩
      cases known

set_option maxHeartbeats 1500000 in
private theorem output_matched {p : Placement} {s final : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop) (memory : final.mem = referenceMemory p s input output) :
    OutputMatches p s final input output := by
  unfold referenceMemory at memory
  unfold OutputMatches
  cases result : reference (callParams p s input) with
  | invalidConfig =>
    intro k i bound
    have same : p.view final = p.view s := MemStable.view (by simpa only [result] using memory)
    rw [same]
  | ok n =>
    have finite : n < 2^64 ∧ n % 8 = 0 := by
      unfold reference at result
      split at result
      · have eq := ShellSize.Result.ok.inj result
        subst n
        exact ⟨contextBytes_fits _ (by assumption), contextBytes_aligned _ _⟩
      · cases result
    refine ⟨finite.1, finite.2, ?_⟩
    intro k i bound
    have changed : final.mem = (writeLayout p s output (callParams p s input) n).mem := by
      simpa only [result] using memory
    change (final.mem[(p.physical (fieldAt output k + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
    rw [changed, b.contiguous k i bound]
    dsimp only [writeLayout]
    have casesK : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases casesK with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [patchWord_outside _ _ _ _ (b.separateFields 0 5 (by decide) i bound)]
      rw [patchWord_outside _ _ _ _ (b.separateFields 0 4 (by decide) i bound)]
      rw [patchWord_outside _ _ _ _ (b.separateFields 0 3 (by decide) i bound)]
      rw [patchWord_outside _ _ _ _ (b.separateFields 0 2 (by decide) i bound)]
      rw [patchWord_outside _ _ _ _ (b.separateFields 0 1 (by decide) i bound)]
      rw [patchWord_byte _ _ _ i bound]
      rfl
    · rw [patchWord_outside _ _ _ _ (b.separateFields 1 5 (by decide) i bound)]
      rw [patchWord_outside _ _ _ _ (b.separateFields 1 4 (by decide) i bound)]
      rw [patchWord_outside _ _ _ _ (b.separateFields 1 3 (by decide) i bound)]
      rw [patchWord_outside _ _ _ _ (b.separateFields 1 2 (by decide) i bound)]
      rw [patchWord_byte _ _ _ i bound]
      rfl
    · rw [patchWord_outside _ _ _ _ (b.separateFields 2 5 (by decide) i bound)]
      rw [patchWord_outside _ _ _ _ (b.separateFields 2 4 (by decide) i bound)]
      rw [patchWord_outside _ _ _ _ (b.separateFields 2 3 (by decide) i bound)]
      rw [patchWord_byte _ _ _ i bound]
      rfl
    · rw [patchWord_outside _ _ _ _ (b.separateFields 3 5 (by decide) i bound)]
      rw [patchWord_outside _ _ _ _ (b.separateFields 3 4 (by decide) i bound)]
      rw [patchWord_byte _ _ _ i bound]
      rfl
    · rw [patchWord_outside _ _ _ _ (b.separateFields 4 5 (by decide) i bound)]
      rw [patchWord_byte _ _ _ i bound]
      rfl
    · rw [patchWord_byte _ _ _ i bound]
      rfl

private theorem output_peers {p : Placement} {s final : Machine} {input output : Address}
    (writes : List (Address × BitVec 8))
    (apart : ∀ w ∈ writes, ∀ k : Fin 6, ∀ i < 8, p.physical (fieldAt output k + BitVec.ofNat 64 i) ≠ w.1)
    (matched : OutputMatches p s final input output) :
    OutputMatches p s (applyPeerWrites final writes) input output := by
  have byte (k : Fin 6) (i : Nat) (bound : i < 8) :
      (p.view (applyPeerWrites final writes)).byteAt (fieldAt output k + BitVec.ofNat 64 i) =
        (p.view final).byteAt (fieldAt output k + BitVec.ofNat 64 i) := by
    clear matched
    induction writes generalizing final with
    | nil => rfl
    | cons w rest ih =>
      change (p.view (applyPeerWrites (VarintLength.RISCV64.patchByte final w.1 w.2) rest)).byteAt _ = _
      rw [ih (fun v member => apart v (by simp [member]))]
      exact view_patch_peer p final w.1 _ w.2 (apart w (by simp) k i bound)
  unfold OutputMatches at *
  cases result : reference (callParams p s input)
  · simp only [result] at matched ⊢
    exact fun k i bound => (byte k i bound).trans (matched k i bound)
  · simp only [result] at matched ⊢
    exact ⟨matched.1, matched.2.1, fun k i bound => (byte k i bound).trans (matched.2.2 k i bound)⟩

theorem refinement {p : Placement} {s : Machine} {base input output stop : Address}
    (entry : Entry p s base input output stop) :
    ∃ final, ClosedExecution base stop (PeerSafe p base input output) s
        (publicTrace base input output (callParams p s input)) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some (reference (callParams p s input)).status ∧
      final.mem = referenceMemory p s input output :=
  invoke entry.boundary entry.loaded entry.pc entry.arg entry.out entry.link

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
    intro w member k i bound
    rw [entry.boundary.contiguous k i bound]
    exact ((safe w member).2.2.2 k i bound).symm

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
    refine ⟨final, run.serial, ?_, stable.2, fun event mem addr atData => data_address mem atData⟩
    intro physical apart
    unfold referenceMemory at memory
    cases result : reference (callParams p s input) with
    | invalidConfig =>
      have same : final.mem = s.mem := by simpa only [result] using memory
      rw [same]
    | ok n =>
      have changed : final.mem = (writeLayout p s output (callParams p s input) n).mem := by
        simpa only [result] using memory
      rw [changed]
      dsimp only [writeLayout]
      rw [patchWord_outside _ _ _ _ (apart 5)]
      rw [patchWord_outside _ _ _ _ (apart 4)]
      rw [patchWord_outside _ _ _ _ (apart 3)]
      rw [patchWord_outside _ _ _ _ (apart 2)]
      rw [patchWord_outside _ _ _ _ (apart 1)]
      rw [patchWord_outside _ _ _ _ (apart 0)]
  · intro p s base input output stop entry
    obtain ⟨final, run, _, _, _⟩ := refinement entry
    exact ⟨final, run.serial, return_pc run.serial, path_bound _ _ _ _,
      fun _ _ => deterministic run.serial⟩
  · exact retires_schedule
  · intro p q s t base input output stop first second same
    obtain ⟨sf, left⟩ := observed_steps first
    obtain ⟨tf, right⟩ := observed_steps second
    exact ⟨sf, tf, left, right, congrArg (publicTrace base input output) same⟩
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

end Libp2p.ShellLayout.RISCV64
