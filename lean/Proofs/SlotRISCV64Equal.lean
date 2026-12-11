import Requirements.SlotRISCV64Equal
import Proofs.SlotRISCV64
import Proofs.ShellPollSetRISCV64Boundary

namespace Libp2p.Slot.RISCV64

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

private theorem data_address {c : Call} {p : Placement} {s : Machine}
    (valid : ValidTable c.extent c.table) {event : Observation} (member : event ∈ trace c p s)
    {addr : Address × Nat} (known : event.data = some addr) :
    addr.2 = 8 ∧ (Readable c addr.1 ∨ addr.1 = c.output) := by
  obtain ⟨site, active, rfl⟩ := List.mem_map.mp member
  have inside : site.val = 11 → low32 (c.handle p s) < countWord c.table := by
    intro atLoad
    have same : site = 11 := Fin.ext atLoad
    subst site
    by_cases h : low32 (c.handle p s) < countWord c.table
    · exact h
    · exfalso
      simp [path, h] at active
  unfold expectedEvent at known
  split at known
  · cases known; exact ⟨rfl, .inl (.inl rfl)⟩
  · cases known; exact ⟨rfl, .inl (.inr (.inr (.inl rfl)))⟩
  · cases known; exact ⟨rfl, .inl (.inr (.inr (.inr (.inl rfl))))⟩
  · cases known; exact ⟨rfl, .inl (.inr (.inl rfl))⟩
  · rename_i atIndex
    cases known
    obtain ⟨off, fits, aligned, eq⟩ := indexed_offset c.table valid (c.handle p s) (inside atIndex)
    exact ⟨rfl, .inl (.inr (.inr (.inr (.inr ⟨off, fits, aligned, by rw [eq]⟩))))⟩
  · cases known; exact ⟨rfl, .inr rfl⟩
  · cases known

private theorem output_matched {c : Call} {p : Placement} {s final : Machine}
    (b : Boundary c p s) (memory : final.mem = referenceMemory c p s) :
    OutputMatches c p s final := by
  intro i bound
  have byte := patchWord_byte s (p.physical c.output) (c.result p s) i bound
  unfold referenceMemory at memory
  rw [← b.contiguous i bound, ← memory] at byte
  change (final.mem[(p.physical (c.output + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  rw [byte]
  rfl

private theorem output_peers {p : Placement} {s final : Machine} {c : Call}
    (writes : List (Address × BitVec 8))
    (apart : ∀ w ∈ writes, ∀ i < 8, p.physical (c.output + BitVec.ofNat 64 i) ≠ w.1)
    (matched : OutputMatches c p s final) :
    OutputMatches c p s (applyPeerWrites final writes) := by
  intro i bound
  have bytes : (p.view (applyPeerWrites final writes)).byteAt (c.output + BitVec.ofNat 64 i) =
      (p.view final).byteAt (c.output + BitVec.ofNat 64 i) := by
    clear matched
    induction writes generalizing final with
    | nil => rfl
    | cons w rest ih =>
      change (p.view (applyPeerWrites (VarintLength.RISCV64.patchByte final w.1 w.2) rest)).byteAt _ = _
      rw [ih (fun v member => apart v (by simp [member]))]
      exact view_patch_peer p final w.1 _ w.2 (apart w (by simp) i bound)
  exact bytes.trans (matched i bound)

private theorem invoke {c : Call} {p : Placement} {s : Machine} (entry : Entry c p s) :
    ∃ final, ClosedExecution c.base c.stop (PeerSafe c p) s (trace c p s) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧ final.mem = referenceMemory c p s :=
  closed_refinement entry.boundary entry.loaded entry.pc entry.stateArg
    entry.descriptorArg entry.handleArg entry.outputArg entry.link

private theorem concurrency : ConcurrencyClaim := by
  intro c p s entry slots size safe
  obtain ⟨serial, run, _, status, memory⟩ := invoke entry
  refine ⟨serial, run.serial, run.schedule slots size safe, ?_, ?_, ?_⟩
  · simpa only [applyPeerWrites_regs] using return_pc run.serial
  · simpa only [applyPeerWrites_regs] using status
  · apply output_peers slots.flatten ?_ (output_matched entry.boundary memory)
    intro w member i bound
    rw [entry.boundary.contiguous i bound]
    exact ((safe w member).2.2.2.1 i bound).symm

theorem equal : Equal requirements := by
  constructor
  · intro c p s entry
    obtain ⟨final, run, _, status, memory⟩ := invoke entry
    exact ⟨final, run.serial, status, memory, output_matched entry.boundary memory⟩
  · intro c p s entry
    obtain ⟨final, run, stable, _, _⟩ := invoke entry
    exact ⟨final, run.serial, return_pc run.serial, stable.1.registers⟩
  · intro c p s entry
    obtain ⟨final, run, stable, _, memory⟩ := invoke entry
    refine ⟨final, run.serial, ?_, stable.2, fun _ member _ known => data_address entry.boundary.valid member known⟩
    intro physical apart
    rw [memory, referenceMemory]
    exact patchWord_outside _ _ _ _ apart
  · intro c p s entry
    obtain ⟨final, run, _, _, _⟩ := invoke entry
    exact ⟨final, run.serial, return_pc run.serial, fun _ _ => deterministic run.serial⟩
  · exact concurrency
  · intro c p q s t first second handleEq headerEq
    obtain ⟨sf, left, _, _, _⟩ := invoke first
    obtain ⟨tf, right, _, _, _⟩ := invoke second
    exact ⟨sf, tf, left.serial, right.serial, by
      have tracePath : path c p s = path c q t := by
        by_cases inside : low32 (c.handle p s) < countWord c.table
        · simp [path, ← handleEq, inside, headerEq inside]
        · simp [path, ← handleEq, inside]
      simp [trace, tracePath, expectedEvent, handleEq]⟩
  · intro c p s entry
    obtain ⟨final, run, stable, status, memory⟩ := invoke entry
    exact ⟨final, run.serial, status, memory, stable.1⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro c p s entry
    obtain ⟨final, run, _, _, _⟩ := invoke entry
    refine ⟨final, run.serial, ?_⟩
    by_cases h : low32 (c.handle p s) < countWord c.table <;>
      by_cases g : low32 (c.header p s) = high32 (c.handle p s) <;>
      by_cases l : high32 (c.header p s) = 0#64 <;>
      simp [trace, path, h, g, l]
  · intro c p s entry
    obtain ⟨final, run, stable, _, _⟩ := invoke entry
    exact ⟨final, run.serial, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩

end Libp2p.Slot.RISCV64
