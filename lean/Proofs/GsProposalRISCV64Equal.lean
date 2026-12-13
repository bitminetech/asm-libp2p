import Requirements.GsProposalRISCV64Equal
import Proofs.GsProposalRISCV64Schedule
import Proofs.VarintLengthRISCV64Output

noncomputable section
namespace Libp2p.GsProposal.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchByte patchWord patchWord_byte applyPeerWrites
  applyPeerWrites_regs region_contains_offset address_offset view_patch_peer)
open ShellSize.RISCV64 (patchWord_outside)

private theorem out_high_address {p c s} (e : Entry p c s) :
    p.physical (c.output + 8) = p.physical c.output + 8 := e.contiguous 8 (by decide)

private theorem two_words_apart (base : Address) (i j : Nat) (hi : i < 8) (hj : j < 8) :
    base + BitVec.ofNat 64 i ≠ base + 8 + BitVec.ofNat 64 j := by
  intro equal
  have offset : BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + j) := by
    rw [show (8 : Address) = BitVec.ofNat 64 8 from rfl, address_offset] at equal
    exact (BitVec.add_right_inj base).mp equal
  have n := congrArg BitVec.toNat offset
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show 8 + j < 2^64 by omega)] at n
  omega

private theorem output_matches {p c s} {t : Machine} (e : Entry p c s)
    (memory : t.mem = referenceMemory p s c) : OutputMatches p c s t := by
  intro i hi
  let words := proposal (selected p s c)
  let low := patchWord s (p.physical c.output) words.1
  let both := patchWord low (p.physical (c.output + 8)) words.2
  change t.mem = both.mem at memory
  change (t.mem[(p.physical (c.output + BitVec.ofNat 64 i)).toNat]?).getD 0 = _ ∧
    (t.mem[(p.physical (c.output + 8 + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  have high : p.physical (c.output + 8 + BitVec.ofNat 64 i) =
      p.physical (c.output + 8) + BitVec.ofNat 64 i := by
    change p.physical (c.output + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) = _
    rw [address_offset, e.contiguous (8 + i) (by unfold outputBytes; omega),
      out_high_address e]
    exact (address_offset (p.physical c.output) 8 i).symm
  rw [memory, e.contiguous i (by unfold outputBytes; omega), high]
  constructor
  · have apart (j : Nat) (hj : j < 8) :
        p.physical c.output + BitVec.ofNat 64 i ≠ p.physical (c.output + 8) + BitVec.ofNat 64 j := by
      rw [out_high_address e]
      exact two_words_apart _ i j hi hj
    change ((patchWord low (p.physical (c.output + 8)) words.2).mem[
      (p.physical c.output + BitVec.ofNat 64 i).toNat]?).getD 0 = _
    rw [patchWord_outside _ _ _ _ apart, patchWord_byte _ _ _ i hi]
    rfl
  · change ((patchWord low (p.physical (c.output + 8)) words.2).mem[
      (p.physical (c.output + 8) + BitVec.ofNat 64 i).toNat]?).getD 0 = _
    rw [patchWord_byte _ _ _ i hi]
    rfl

private theorem stores_frame {p c s} {t : Machine} (e : Entry p c s) (memory : t.mem = referenceMemory p s c)
    (a : Address) (apart : ∀ j : Fin outputBytes, a ≠ p.physical c.output + BitVec.ofNat 64 j.val) :
    t.mem[a.toNat]? = s.mem[a.toNat]? := by
  rw [memory]
  unfold referenceMemory
  rw [patchWord_outside _ _ _ _ (fun j hj => by
    rw [out_high_address e, show (8 : Address) = BitVec.ofNat 64 8 from rfl, address_offset]
    exact apart ⟨8 + j, by unfold outputBytes; omega⟩)]
  exact patchWord_outside _ _ _ _ (fun j hj => apart ⟨j, by unfold outputBytes; omega⟩)

private theorem allowed_write {p c s} (e : Entry p c s) {a : Address}
    (present : dataWrites c a) (i : Nat) (within : i < 8) :
    Allowed c true (a + BitVec.ofNat 64 i) := by
  rcases present with rfl | rfl
  · exact region_contains_offset _ e.outputValid _ (by change i < 16; omega)
  · change (⟨c.output, outputBytes⟩ : Region).Contains
      (c.output + BitVec.ofNat 64 8 + BitVec.ofNat 64 i)
    rw [address_offset]
    exact region_contains_offset _ e.outputValid _ (by change 8 + i < 16; omega)

private theorem accesses {p c s} (e : Entry p c s) (event : Observation)
    (seen : event ∈ publicTrace c (selected p s c)) (written : Bool) (a : Address) (n : Nat)
    (access : event.data = some (written, a, n)) (i : Nat) (within : i < n) :
    Allowed c written (a + BitVec.ofNat 64 i) := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp seen
  change slotAccess c (selected p s c) k = some (written, a, n) at access
  unfold slotAccess at access
  split at access <;> try simp only [Option.some.injEq, Prod.mk.injEq] at access
  · obtain ⟨rfl, rfl, rfl⟩ := access
    exact (read_span e (.inl rfl)).2 i within
  · obtain ⟨rfl, rfl, rfl⟩ := access
    exact (read_span e (.inr (.inl rfl))).2 i within
  · obtain ⟨rfl, rfl, rfl⟩ := access
    exact (read_span e (.inr (.inr (.inl rfl)))).2 i within
  · obtain ⟨rfl, rfl, rfl⟩ := access
    exact (read_span e (.inr (.inr (.inr ⟨_, .inl rfl⟩)))).2 i within
  · obtain ⟨rfl, rfl, rfl⟩ := access
    exact (read_span e (.inr (.inr (.inr ⟨_, .inr rfl⟩)))).2 i within
  · obtain ⟨rfl, rfl, rfl⟩ := access
    exact allowed_write e (.inl rfl) i within
  · obtain ⟨rfl, rfl, rfl⟩ := access
    exact allowed_write e (.inr rfl) i within
  · simp at access

private theorem view_peers (p : Placement) (s : Machine) (addr : Address)
    (writes : List (Address × BitVec 8)) (apart : ∀ w ∈ writes, p.physical addr ≠ w.1) :
    (p.view (applyPeerWrites s writes)).byteAt addr = (p.view s).byteAt addr := by
  induction writes generalizing s with
  | nil => rfl
  | cons w tail ih =>
    change (p.view (applyPeerWrites (patchByte s w.1 w.2) tail)).byteAt addr = _
    rw [ih _ (fun x hx => apart x (List.mem_cons_of_mem _ hx)),
      view_patch_peer p s w.1 addr w.2 (apart w List.mem_cons_self)]

private theorem peers_keep_output {p c s} {t : Machine} (e : Entry p c s) (serial : OutputMatches p c s t)
    (writes : List (Address × BitVec 8)) (safe : ∀ w ∈ writes, PeerSafe p c w.1) :
    OutputMatches p c s (applyPeerWrites t writes) := by
  intro i hi
  obtain ⟨first, second⟩ := serial i hi
  have apart (j : Nat) (hj : j < outputBytes) (w : Address × BitVec 8) (member : w ∈ writes) :
      p.physical (c.output + BitVec.ofNat 64 j) ≠ w.1 := by
    intro hit
    exact (safe w member).2 (.inr ⟨⟨j, hj⟩, (e.contiguous j hj).symm.trans hit⟩)
  rw [view_peers p t _ writes (apart i (by unfold outputBytes; omega)), first]
  rw [show c.output + 8 + BitVec.ofNat 64 i =
      c.output + BitVec.ofNat 64 (8 + i) from address_offset _ 8 i,
    view_peers p t _ writes (apart (8 + i) (by unfold outputBytes; omega))]
  refine ⟨rfl, ?_⟩
  simpa only [← address_offset c.output 8 i] using second

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro p c s e
    have memory := final_memory p c s e
    exact ⟨state18 p c s, (actual_path p c s e).serial, final_status p c s, memory,
      output_matches e memory⟩
  · intro p c s e
    exact ⟨state18 p c s, (actual_path p c s e).serial, final_pc p c s,
      (final_regs p c s e).registers⟩
  · intro p c s e
    have stable := (stable_path p c s e).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact ⟨state18 p c s, (actual_path p c s e).serial, stable.2,
      stores_frame e (final_memory p c s e), accesses e⟩
  · intro p c s e
    have run := (actual_path p c s e).serial
    exact ⟨state18 p c s, run, final_pc p c s, by rfl, fun _ _ r => r.deterministic run⟩
  · intro p c s e slots count safe
    have path := actual_path p c s e
    have bound : slots.length = (publicTrace c (selected p s c)).length + 1 := count
    have memory := final_memory p c s e
    refine ⟨state18 p c s, path.serial, memory, path.schedule slots bound safe, ?_, ?_, ?_⟩
    · rw [applyPeerWrites_regs]
      exact final_pc p c s
    · rw [applyPeerWrites_regs]
      exact final_status p c s
    · exact peers_keep_output e (output_matches e memory) _ safe
  · intro p q c s t e f v12Same v13Same indexSame
    have same : selected p s c = selected q t c := by
      simp only [selected, v12Same, v13Same, indexSame]
    exact ⟨state18 p c s, state18 q c t, (actual_path p c s e).serial, (actual_path q c t f).serial,
      congrArg (publicTrace c) same⟩
  · intro p c s e
    exact ⟨state18 p c s, (actual_path p c s e).serial, final_status p c s,
      final_memory p c s e, final_regs p c s e⟩
  · exact ⟨by decide +kernel, fun p c s e => ⟨state18 p c s, (actual_path p c s e).serial, rfl⟩⟩
  · intro p c s e
    have frame := final_regs p c s e
    exact ⟨state18 p c s, (actual_path p c s e).serial, frame.tags, frame.effects, frame.cycles, frame.choices⟩

#print axioms equal

end Libp2p.GsProposal.RISCV64
