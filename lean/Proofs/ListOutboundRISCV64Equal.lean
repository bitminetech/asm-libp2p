import Requirements.ListOutboundRISCV64Equal
import Proofs.ListOutboundRISCV64
import Proofs.ShellPollSetRISCV64Boundary

namespace Libp2p.ListOutbound.RISCV64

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

set_option maxRecDepth 6000 in

private theorem data_address {c : Call} {p : Placement} {s : Machine} {event : Observation}
    (member : event ∈ trace c p s) {addr : Address × Nat} (known : event.data = some addr) :
    Readable c p s addr.1 addr.2 ∨ (addr.1 = c.output ∧ addr.2 = 8) := by
  obtain ⟨site, _, rfl⟩ := List.mem_map.mp member
  unfold expectedEvent at known
  split at known
  · cases known; exact .inl (.inl ⟨rfl, rfl⟩)
  · cases known; exact .inl (.inr (.inl ⟨rfl, rfl⟩))
  · cases known; exact .inl (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  · cases known; exact .inl (.inr (.inr (.inr ⟨rfl, rfl⟩)))
  · cases known; exact .inr ⟨rfl, rfl⟩
  · cases known

open Libp2p.VarintLength.RISCV64 (address_offset region_contains_offset)

private theorem region_span (base : Address) (size offset width : Nat)
    (valid : (⟨base, size⟩ : Region).Valid) (fit : offset + width ≤ size) :
    Span ⟨base, size⟩ (base + BitVec.ofNat 64 offset) width := by
  intro i inside
  rw [address_offset]
  exact region_contains_offset _ valid _ (show offset + i < size by omega)

private theorem data_span {c : Call} {p : Placement} {s : Machine} (b : Boundary c p s)
    {addr : Address × Nat} (access : Readable c p s addr.1 addr.2 ∨ (addr.1 = c.output ∧ addr.2 = 8)) :
    Span ⟨c.input, 8⟩ addr.1 addr.2 ∨ Span ⟨c.list, c.listBytes⟩ addr.1 addr.2 ∨
      Span ⟨c.state, c.extent⟩ addr.1 addr.2 ∨ Span ⟨c.output, 8⟩ addr.1 addr.2 := by
  obtain ⟨address, size⟩ := addr
  rcases access with read | ⟨rfl, rfl⟩
  · rcases read with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (by simpa using region_span c.input 8 0 8 b.inputValid (by decide))
    · right; left
      have location : c.listCell p s = c.list + BitVec.ofNat 64 (4 * (c.index p s).toNat) := by
        unfold Call.listCell
        rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_mul, BitVec.ofNat_toNat]
        change c.list + c.index p s * 4 = c.list + 4 * c.index p s
        rw [BitVec.mul_comm (c.index p s)]
      rw [location]
      exact region_span _ _ _ _ b.listValid (list_entry_fits b.layout)
    · right; right; left
      have header := b.layout.table.offsetAfterHeader
      have table := b.layout.table.tableFits
      unfold PeerAt.stateHeaderSize at header
      exact region_span c.state c.extent 1328 8 b.stateValid (by omega)
    · right; right; left
      have location : c.flags p s = c.state + BitVec.ofNat 64
          (PeerAt.slotOffset (c.start p s).toNat (c.peer p s).toNat + flagsOffset) := by
        unfold Call.flags flagsOffset
        rw [BitVec.ofNat_add, ← PeerAt.scalarOffset]
        simp only [BitVec.add_assoc]
        rfl
      rw [location]
      exact region_span _ _ _ _ b.stateValid (flags_fit b.layout)
  · exact Or.inr (Or.inr (Or.inr (by simpa using region_span c.output 8 0 8 b.outputValid (by decide))))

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
    ∃ final, ClosedExecution c.base c.stop (PeerSafe c p s) s (trace c p s) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧ final.mem = referenceMemory c p s :=
  closed_refinement entry.boundary entry.loaded entry.pc entry.listArg
    entry.indexArg entry.stateArg entry.outputArg entry.link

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
  · intro c p s entry list table select flag
    obtain ⟨final, run, _, status, memory⟩ := invoke entry
    refine ⟨final, run.serial, status, memory, output_matched entry.boundary memory, ?_⟩
    have small : (c.peer p s).toNat < 2^32 := by
      have valid := entry.boundary.layout.peerValid
      have bound := entry.boundary.layout.table.countBound
      unfold PeerAt.maxPeers at bound
      omega
    have peer : (UInt32.ofNat (c.peer p s).toNat).toNat = (c.peer p s).toNat := by
      simp [Nat.mod_eq_of_lt small]
    unfold lookup
    rw [select]
    change (table[(UInt32.ofNat (c.peer p s).toNat).toNat]?.bind
      (fun flags => some (outbound flags))).map outcome = _
    rw [peer, flag]
    rfl
  · intro c p s entry
    obtain ⟨final, run, stable, _, _⟩ := invoke entry
    exact ⟨final, run.serial, return_pc run.serial, stable.1.registers⟩
  · intro c p s entry
    obtain ⟨final, run, stable, _, memory⟩ := invoke entry
    refine ⟨final, run.serial, ?_, stable.2, fun _ member _ known =>
      ⟨data_address member known, data_span entry.boundary (data_address member known)⟩⟩
    intro physical apart
    rw [memory, referenceMemory]
    exact patchWord_outside _ _ _ _ apart
  · intro c p s entry
    obtain ⟨final, run, _, _, _⟩ := invoke entry
    exact ⟨final, run.serial, return_pc run.serial, fun _ _ => deterministic run.serial⟩
  · exact concurrency
  · intro c p q s t first second list flags
    obtain ⟨sf, left, _, _, _⟩ := invoke first
    obtain ⟨tf, right, _, _, _⟩ := invoke second
    refine ⟨sf, tf, left.serial, right.serial, ?_⟩
    unfold trace
    apply List.map_congr_left
    intro site _
    simp only [expectedEvent, list, flags]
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

end Libp2p.ListOutbound.RISCV64
