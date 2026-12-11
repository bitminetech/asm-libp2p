import Requirements.WakeAtRISCV64Equal
import Proofs.WakeAtRISCV64
import Proofs.WakeAtRISCV64Interleavings
import Proofs.ShellPollSetRISCV64Boundary

namespace Libp2p.WakeAt.RISCV64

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
      have small : ∀ candidate ∈ sites, candidate.offset < 2^64 := by decide +kernel
      rw [BitVec.add_comm base _, BitVec.add_comm base _] at offsetPC
      have bits := congrArg (· - base) offsetPC
      simp only [BitVec.add_sub_cancel] at bits
      have sameOffset := congrArg BitVec.toNat bits
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (small site member),
        Nat.mod_eq_of_lt (small alternate ‹alternate ∈ sites›)] at sameOffset
      simp only [observe, sameEncoding, sameOffset]

private theorem path_bound (base input output : Address) (earlier : Bool) :
    (publicTrace base input output earlier).length = if earlier then 6 else 5 := by
  cases earlier <;> rfl

private theorem data_address {base input output : Address} {earlier : Bool}
    {event : Observation} (member : event ∈ publicTrace base input output earlier)
    {access : Address × Nat} (known : event.data = some access) :
    access = (input, 8) ∨ access = (output, 8) := by
  obtain ⟨site, _, rfl⟩ := List.mem_map.mp member
  unfold publicEvent at known
  split at known
  · exact .inl (Option.some.inj known).symm
  split at known
  · exact .inr (Option.some.inj known).symm
  · cases known

private theorem output_matched {p : Placement} {s final : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop)
    (memory : final.mem = referenceMemory p s input output) :
    OutputMatches p s final input output := by
  intro i bound
  by_cases earlier : word p s input < word p s output
  · rw [referenceMemory, if_pos earlier] at memory
    rw [if_pos earlier]
    have byte := patchWord_byte s (p.physical output)
      (deadline (word p s output) (word p s input)) i bound
    rw [← b.contiguous i bound, ← memory] at byte
    change (final.mem[(p.physical (output + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
    rw [byte]
    rfl
  · rw [referenceMemory, if_neg earlier] at memory
    rw [if_neg earlier]
    change (final.mem[(p.physical (output + BitVec.ofNat 64 i)).toNat]?).getD 0 =
      (s.mem[(p.physical (output + BitVec.ofNat 64 i)).toNat]?).getD 0
    rw [memory]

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

private theorem invoke {p : Placement} {s : Machine} {base input output stop : Address}
    (entry : Entry p s base input output stop) :
    ∃ final, ClosedExecution base stop (PeerSafe p base input output stop) s
        (trace p s base input output) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = referenceMemory p s input output :=
  refinement entry.boundary entry.loaded entry.pc entry.inputArg entry.outputArg entry.link

theorem observed_steps {p : Placement} {s : Machine} {base input output stop : Address}
    (entry : Entry p s base input output stop) :
    ∃ final, Run p s final base input output stop := by
  obtain ⟨final, run, _, _, _⟩ := invoke entry
  exact ⟨final, run.serial⟩

theorem retires_schedule : ConcurrencyClaim := by
  intro p s base input output stop entry slots size safe
  obtain ⟨serial, run, _, status, memory⟩ := invoke entry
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
    obtain ⟨final, run, _, status, memory⟩ := invoke entry
    exact ⟨final, run.serial, status, memory, output_matched entry.boundary memory⟩
  · intro p s base input output stop entry
    obtain ⟨final, run, stable, _, _⟩ := invoke entry
    exact ⟨final, run.serial, return_pc run.serial, stable.1.registers⟩
  · intro p s base input output stop entry
    obtain ⟨final, run, stable, _, memory⟩ := invoke entry
    refine ⟨final, run.serial, ?_, stable.2, entry.boundary.inputValid, entry.boundary.outputValid, fun event mem addr atData => data_address mem atData⟩
    intro physical apart
    rw [memory, referenceMemory]
    split
    · exact patchWord_outside _ _ _ _ apart
    · rfl
  · intro p s base input output stop entry
    obtain ⟨final, run, _, _, _⟩ := invoke entry
    exact ⟨final, run.serial, return_pc run.serial,
      fun _ _ => deterministic run.serial⟩
  · exact retires_schedule
  · intro p q s t base input output stop first second next old
    obtain ⟨sf, left⟩ := observed_steps first
    obtain ⟨tf, right⟩ := observed_steps second
    exact ⟨sf, tf, left, right, by simp [trace, earlier, next, old]⟩
  · intro p s base input output stop entry
    obtain ⟨final, run, stable, status, memory⟩ := invoke entry
    exact ⟨final, run.serial, status, memory, stable.1⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro p s base input output stop entry
    obtain ⟨final, run⟩ := observed_steps entry
    exact ⟨final, run, path_bound _ _ _ _⟩
  · intro p s base input output stop entry
    obtain ⟨final, run, stable, _, _⟩ := invoke entry
    exact ⟨final, run.serial, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩

end Libp2p.WakeAt.RISCV64
