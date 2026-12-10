import Requirements.PBSizeRISCV64Equal
import Proofs.PBSizeRISCV64Invocation

namespace Libp2p.PBSize.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchByte patchWord patchWord_byte view_patch_peer)
open Libp2p.ShellPollEvents.RISCV64 (patchWord_outside)

private theorem output_byte {p : Placement} {s t : Machine} {base f l o stop : Address}
    (b : Boundary p s base f l o stop) (v : Address)
    (mem : t.mem = (patchWord s (p.physical o) v).mem)
    (i : Nat) (bound : i < 8) :
    (p.view t).byteAt (o + BitVec.ofNat 64 i) = (v >>> (8 * i)).setWidth 8 := by
  have byte := patchWord_byte s (p.physical o) v i bound
  rw [← b.contiguous i bound, ← mem] at byte
  change (t.mem[(p.physical (o + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  rw [byte]
  rfl

private theorem stable_byte {p : Placement} (s : Machine) (address : Address) (writes : Writes)
    (safe : ∀ w ∈ writes, p.physical address ≠ w.1) :
    (p.view (applyPeerWrites s writes)).byteAt address = (p.view s).byteAt address := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (p.view (applyPeerWrites (patchByte s w.1 w.2) rest)).byteAt address = _
    rw [ih _ (fun w h => safe w (List.mem_cons_of_mem _ h)),
      view_patch_peer _ _ _ _ _ (safe w List.mem_cons_self)]

private theorem output_peers {p : Placement} {s t : Machine} {base f l o stop : Address} {n : Nat}
    (b : Boundary p s base f l o stop) (out : Output p o s t n)
    (writes : Writes) (safe : ∀ w ∈ writes, PeerSafe p base f l o w.1) :
    Output p o s (applyPeerWrites t writes) n := by
  have same (i : Nat) (bound : i < 8) :
      (p.view (applyPeerWrites t writes)).byteAt (o + BitVec.ofNat 64 i) =
        (p.view t).byteAt (o + BitVec.ofNat 64 i) :=
    stable_byte _ _ _ (fun w h => by
      rw [b.contiguous i bound]
      exact ((safe w h).2.2.2.2 i bound).symm)
  unfold Output at *
  by_cases fits : n < 2^64
  · simp only [if_pos fits, peers_regs]
    simp only [if_pos fits] at out
    exact ⟨out.1, fun i hi => (same i hi).trans (out.2 i hi)⟩
  · simp only [if_neg fits, peers_regs]
    simp only [if_neg fits] at out
    exact ⟨out.1, fun i hi => (same i hi).trans (out.2 i hi)⟩

private theorem execution {p : Placement} {s : Machine} {base f l o stop : Address}
    (e : Entry p s base f l o stop) :
    ∃ t, ClosedRun p base f l o (path p s f l) s t ∧ Serial p base f l o s t ∧ ABI s t stop ∧
      Output p o s t (WireLength (inputWord p s f) (inputWord p s l)) ∧
      Stable p s t ∧ (∀ a, Outside p o a → t.mem[a.toNat]? = s.mem[a.toNat]?) ∧
      FirstReturn base stop (path p s f l) s t := by
  obtain ⟨t, run, stable, pc, status, memory⟩ :=
    invocation e.boundary e.image e.pc e.fieldPtr e.lengthPtr e.outputPtr e.returnPtr
  have spec : WireLength (inputWord p s f) (inputWord p s l) = size (inputWord p s f) (inputWord p s l) := by
    simp only [WireLength, size, List.length_append]
  change t.regs.get? .x10 = some (sizeStatus (inputWord p s f) (inputWord p s l)) at status
  change t.mem = (match result (inputWord p s f) (inputWord p s l) with
    | none => s.mem
    | some word => (patchWord s (p.physical o) word.toBitVec).mem) at memory
  refine ⟨t, run, run.observe, ⟨pc, stable.1.registers⟩, ?_, stable, ?_,
    run.serial.first_return pc e.boundary.returnOutside⟩
  · rw [spec]
    unfold Output
    by_cases fits : size (inputWord p s f) (inputWord p s l) < 2^64
    · simp only [sizeStatus, result, if_pos fits] at status memory ⊢
      exact ⟨status, output_byte e.boundary _ memory⟩
    · simp only [sizeStatus, result, if_neg fits] at status memory ⊢
      exact ⟨status, fun i _ => by change (t.mem[(p.physical (o + BitVec.ofNat 64 i)).toNat]?).getD 0 = _; rw [memory]; rfl⟩
  · intro a apart
    cases chosen : result (inputWord p s f) (inputWord p s l) with
    | none => rw [chosen] at memory; rw [memory]
    | some word =>
      rw [chosen] at memory
      rw [memory]
      exact patchWord_outside _ _ _ _ apart

theorem reference : ReferenceClaim := by
  intro p s base f l o stop e
  obtain ⟨t, _, trace, _, out, _⟩ := execution e
  exact ⟨t, trace, out⟩

theorem abi : ABIClaim := by
  intro p s base f l o stop e
  obtain ⟨t, _, trace, abi, _⟩ := execution e
  exact ⟨t, trace, abi⟩

theorem memorySafety : MemoryClaim := by
  intro p s base f l o stop e
  obtain ⟨t, _, trace, _, _, stable, memory, _⟩ := execution e
  exact ⟨t, trace, stable.2, memory⟩

theorem termination : TerminationClaim := by
  intro p s base f l o stop e
  obtain ⟨t, _, trace, _, _, _, _, returns⟩ := execution e
  exact ⟨t, trace, returns, path_bound _ _⟩

theorem concurrency : ConcurrencyClaim := by
  intro p s base f l o stop e slots count safe
  obtain ⟨t, run, trace, abi, output, _⟩ := execution e
  refine ⟨t, trace, run.schedule slots count safe, ?_, output_peers e.boundary output _ safe⟩
  unfold ABI at *
  rw [peers_regs]
  exact abi

theorem public_trace : PublicTraceClaim := by
  intro p q s t base f l o stop es et field len
  obtain ⟨a, _, sa, _⟩ := execution es
  obtain ⟨b, _, tb, _⟩ := execution et
  exact ⟨a, b, sa, tb, by simp only [trace, path, field, len]⟩

theorem disclosure : DisclosureClaim := by
  intro p s base f l o stop e
  obtain ⟨t, _, trace, _, out, stable, memory, _⟩ := execution e
  exact ⟨t, trace, out, stable.1, memory⟩

theorem timing : TimingClaim := ⟨by decide +kernel, termination⟩

theorem effects : EffectsClaim := by
  intro p s base f l o stop e
  obtain ⟨t, _, trace, _, _, stable, _⟩ := execution e
  exact ⟨t, trace, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩

theorem equal : Discv5.Baseline.Equal requirements :=
  ⟨reference, abi, memorySafety, termination, concurrency, public_trace, disclosure, timing, effects⟩

#print axioms equal

end Libp2p.PBSize.RISCV64
