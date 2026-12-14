import Proofs.KeepOutboundRISCV64Spill

namespace Libp2p.KeepOutbound.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement

open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 83}


open ShellPollSet.RISCV64 (patchWord_outside)
open MplexHeader.RISCV64 (mapped_equal)

theorem spillAll (c : Call) (p : Mapping) (s : Machine) (saved : Fin 13 → Address) :
    spillMem c p s saved 13 = stored c p s saved := by
  rw [spillMem, List.take_of_length_le (by simp)]
  rfl

theorem spilled (e : Entry c p s saved) (n : Nat) (hn : n ≤ 13) (k : Fin 13) (hk : k.val < n) :
    word p (spillMem c p s saved n) (c.slot (slotOf k)) = saved k := by
  induction n with
  | zero => omega
  | succ n ih =>
    let l : Fin 13 := ⟨n,by omega⟩
    rw [spillNext c p s saved l]
    by_cases eq : k = l
    · rw [eq]
      exact read_slot e (slotOf l) (saved l) (spillMem c p s saved l.val)
    · have diff : slotOf k ≠ slotOf l := fun same => eq (Fin.ext (congrArg (fun x : Fin 16 => x.val) same))
      exact (patchPreserves (slots e _ _ diff) _ _).trans (ih (by omega) (by
        have neq : k.val ≠ n := fun h => eq (Fin.ext h)
        omega))

theorem spillOther (e : Entry c p s saved) {r : Region} (hr : r ∈ regions c)
    (ne : r ≠ stackRegion c) (n : Nat) (hn : n ≤ 13) {a : Address} (ha : r.Contains a) :
    (p.view (spillMem c p s saved n)).byteAt a = (p.view s).byteAt a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let k : Fin 13 := ⟨n,by omega⟩
    rw [spillNext c p s saved k,← ih (by omega)]
    have span : Span r a 1 := by
      intro i hi
      have : i = 0 := by omega
      simpa [this] using ha
    have apart := outsideStack e hr ne span (slotOf k) 0 (by decide)
    simp at apart
    change ((patchWord _ _ _).mem[(p.physical a).toNat]?).getD 0 = _
    rw [patchWord_outside _ _ _ _ apart]
    rfl

theorem storedOther (e : Entry c p s saved) {r : Region} (hr : r ∈ regions c)
    (ne : r ≠ stackRegion c) {a : Address} {n : Nat} (span : Span r a n) :
    mappedBytes (p.view (stored c p s saved)) a n = mappedBytes (p.view s) a n := by
  rw [← spillAll]
  exact mapped_equal n fun k hk => spillOther e hr ne 13 (Nat.le_refl _) (span k hk)

end Libp2p.KeepOutbound.RISCV64
