import Requirements.McArgsRISCV64Equal
import Proofs.McArgsRISCV64
import Proofs.ShellPollSetRISCV64Boundary

namespace Libp2p.McArgs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64
  (patchWord applyPeerWrites view_patch_peer patchWord_byte address_offset region_contains_offset)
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

set_option maxRecDepth 6000 in

private theorem data_address {c : Call} {event : Observation} {addr : Address × Nat}
    (seen : event ∈ trace c) (data : event.data = some addr) :
    Readable c addr.1 addr.2 ∨ ∃ out, addr.1 = c.output out ∧ addr.2 = 8 := by
  obtain ⟨site, _, rfl⟩ := List.mem_map.mp seen
  obtain ⟨i, bound⟩ := site
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [expectedEvent, Option.some.injEq, reduceCtorEq] at data
  all_goals subst addr
  · exact .inl ⟨rfl, .inl rfl⟩
  · exact .inr ⟨0, rfl, rfl⟩
  · exact .inl ⟨rfl, .inr (.inl rfl)⟩
  · exact .inr ⟨1, rfl, rfl⟩
  · exact .inl ⟨rfl, .inr (.inr (.inl rfl))⟩
  · exact .inr ⟨2, rfl, rfl⟩
  · exact .inl ⟨rfl, .inr (.inr (.inr rfl))⟩
  · exact .inr ⟨3, rfl, rfl⟩

private theorem region_span (base : Address) (size offset width : Nat)
    (valid : (⟨base, size⟩ : Region).Valid) (fit : offset + width ≤ size) :
    Span ⟨base, size⟩ (base + BitVec.ofNat 64 offset) width := by
  intro i inside
  rw [address_offset]
  exact region_contains_offset _ valid _ (show offset + i < size by omega)

private theorem data_span {c : Call} {p : Placement} {s : Machine} (b : Boundary c p s)
    {addr : Address × Nat} (data : Readable c addr.1 addr.2 ∨ ∃ out, addr.1 = c.output out ∧ addr.2 = 8) :
    Span ⟨c.state, c.extent⟩ addr.1 addr.2 ∨ ∃ out, Span ⟨c.output out, 8⟩ addr.1 addr.2 := by
  obtain ⟨address, n⟩ := addr
  rcases data with read | ⟨out, rfl, rfl⟩
  · left
    have width : n = 8 := read.1
    subst n
    intro i bound
    obtain ⟨k, hk, location⟩ := reader_byte b read i bound
    rw [location]
    exact region_contains_offset _ b.stateValid _ hk
  · exact .inr ⟨out, by simpa using region_span (c.output out) 8 0 8 (b.outputValid out) (by decide)⟩

private theorem output_matched {c : Call} {p : Placement} {s final : Machine}
    (b : Boundary c p s) (memory : final.mem = referenceMemory c p s) :
    OutputMatches c p s final := by
  intro out i bound
  change (final.mem[(p.physical (c.output out + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  rw [b.contiguous out i bound, memory]
  have later (a : Fin 4) (different : out ≠ a) (t : Machine) :=
    patchWord_outside t (p.physical (c.output a)) (c.result p s a)
      (p.physical (c.output out) + BitVec.ofNat 64 i) (b.outputsApart out a different i bound)
  have choices : out = 0 ∨ out = 1 ∨ out = 2 ∨ out = 3 := by
    have small : out.val < 4 := out.isLt
    have possibilities : out.val = 0 ∨ out.val = 1 ∨ out.val = 2 ∨ out.val = 3 := by omega
    rcases possibilities with h | h | h | h
    · exact .inl (Fin.ext h)
    · exact .inr (.inl (Fin.ext h))
    · exact .inr (.inr (.inl (Fin.ext h)))
    · exact .inr (.inr (.inr (Fin.ext h)))
  unfold referenceMemory resultState
  rcases choices with h | h | h | h
  · subst out
    rw [later 3 (by decide) _, later 2 (by decide) _, later 1 (by decide) _, patchWord_byte _ _ _ i bound]
    rfl
  · subst out
    rw [later 3 (by decide) _, later 2 (by decide) _, patchWord_byte _ _ _ i bound]
    rfl
  · subst out
    rw [later 3 (by decide) _, patchWord_byte _ _ _ i bound]
    rfl
  · subst out
    rw [patchWord_byte _ _ _ i bound]
    rfl

private theorem output_peers {p : Placement} {s final : Machine} {c : Call}
    (writes : List (Address × BitVec 8))
    (apart : ∀ w ∈ writes, ∀ out, ∀ i < 8, p.physical (c.output out + BitVec.ofNat 64 i) ≠ w.1)
    (matched : OutputMatches c p s final) :
    OutputMatches c p s (applyPeerWrites final writes) := by
  intro out i bound
  have bytes : (p.view (applyPeerWrites final writes)).byteAt (c.output out + BitVec.ofNat 64 i) =
      (p.view final).byteAt (c.output out + BitVec.ofNat 64 i) := by
    clear matched
    induction writes generalizing final with
    | nil => rfl
    | cons w rest ih =>
      change (p.view (applyPeerWrites (VarintLength.RISCV64.patchByte final w.1 w.2) rest)).byteAt _ = _
      rw [ih (fun v member => apart v (by simp [member]))]
      exact view_patch_peer p final w.1 _ w.2 (apart w (by simp) out i bound)
  exact bytes.trans (matched out i bound)

private theorem invoke {c : Call} {p : Placement} {s : Machine} (entry : Entry c p s) :
    ∃ final, ClosedExecution c.base c.stop (PeerSafe c p) s (trace c) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧ final.mem = referenceMemory c p s :=
  closed_refinement entry.boundary entry.loaded entry.pc entry.stateArg
    entry.indexArg entry.slotsArg entry.entriesArg entry.strideArg entry.link

private theorem concurrency : ConcurrencyClaim := by
  intro c p s entry slots size safe
  obtain ⟨serial, run, _, status, memory⟩ := invoke entry
  refine ⟨serial, run.serial, run.schedule slots size safe, ?_, ?_, ?_⟩
  · simpa only [applyPeerWrites_regs] using return_pc run.serial
  · simpa only [applyPeerWrites_regs] using status
  · apply output_peers slots.flatten ?_ (output_matched entry.boundary memory)
    intro w member out i bound
    rw [entry.boundary.contiguous out i bound]
    exact ((safe w member).2.2.1 out i bound).symm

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
    refine ⟨final, run.serial, ?_, stable.2, fun _ member _ known =>
      ⟨data_address member known, data_span entry.boundary (data_address member known)⟩⟩
    intro physical apart
    rw [memory, referenceMemory, resultState]
    rw [patchWord_outside _ _ _ _ (apart 3), patchWord_outside _ _ _ _ (apart 2),
      patchWord_outside _ _ _ _ (apart 1), patchWord_outside _ _ _ _ (apart 0)]
  · intro c p s entry
    obtain ⟨final, run, _, _, _⟩ := invoke entry
    exact ⟨final, run.serial, return_pc run.serial, fun _ _ => deterministic run.serial⟩
  · exact concurrency
  · intro c p q s t first second
    obtain ⟨sf, left, _, _, _⟩ := invoke first
    obtain ⟨tf, right, _, _, _⟩ := invoke second
    exact ⟨sf, tf, left.serial, right.serial, rfl⟩
  · intro c p s entry
    obtain ⟨final, run, stable, status, memory⟩ := invoke entry
    exact ⟨final, run.serial, status, memory, stable.1⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro c p s entry
    obtain ⟨final, run, _, _, _⟩ := invoke entry
    exact ⟨final, run.serial, rfl⟩
  · intro c p s entry
    obtain ⟨final, run, stable, _, _⟩ := invoke entry
    exact ⟨final, run.serial, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩

#print axioms equal

end Libp2p.McArgs.RISCV64
