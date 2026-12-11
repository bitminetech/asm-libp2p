import Proofs.ByteComparisonRISCV64Suffix
import Proofs.VarintPutRISCV64Output

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (patchWord)

set_option Elab.async false
set_option maxRecDepth 4000

theorem mapped_equal {v w : LinuxMapping} {a : Address} (n : Nat)
    (same : ∀ i < n, v.byteAt (a + BitVec.ofNat 64 i) = w.byteAt (a + BitVec.ofNat 64 i)) :
    mappedBytes v a n = mappedBytes w a n := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => simpa [mappedBytes] using same 0 (by decide)
      | succ n =>
        simp only [mappedBytes]
        rw [show v.byteAt a = w.byteAt a by simpa using same 0 (by omega)]
        rw [ih (n + 1) (by omega) (a := a + 1#64)]
        intro i hi
        have eq := same (i + 1) (by omega)
        simpa [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)] using eq

theorem mapped_saved_word (p : Placement) (s : Machine) (address value : Address)
    (contiguous : ∀ i < 8, p.physical (address + BitVec.ofNat 64 i) =
      p.physical address + BitVec.ofNat 64 i) :
    mappedBytes (p.view (VarintPut.RISCV64.patchWord s (p.physical address) value)) address 8 = value := by
  let ram := p.view (VarintPut.RISCV64.patchWord s (p.physical address) value)
  have lane (i : Nat) (hi : i < 8) :
      ram.byteAt (address + BitVec.ofNat 64 i) = value.extractLsb' (8 * i) 8 := by
    exact VarintPut.RISCV64.patchWord_view_index p s (p.physical address) value
      (address + BitVec.ofNat 64 i) i hi (contiguous i hi)
  have b0 : ram.byteAt address = value.extractLsb' 0 8 := by simpa using lane 0 (by decide)
  change mappedBytes ram address 8 = _
  simp only [mappedBytes, BitVec.add_assoc]
  rw [b0]
  rw [show 1#64 + 1#64 = 2#64 by decide,
    show 1#64 + 2#64 = 3#64 by decide, show 1#64 + 3#64 = 4#64 by decide,
    show 1#64 + 4#64 = 5#64 by decide, show 1#64 + 5#64 = 6#64 by decide,
    show 1#64 + 6#64 = 7#64 by decide]
  rw [lane 1 (by decide), lane 2 (by decide), lane 3 (by decide), lane 4 (by decide),
    lane 5 (by decide), lane 6 (by decide), lane 7 (by decide)]
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 56 = 48 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 48 = 40 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 40 = 32 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 32 = 24 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8), BitVec.extractLsb'_eq_self]


theorem viewPut (p : Placement) (s : Machine) (r : Register) (v : RegisterType r) :
    p.view (put s r v) = p.view s := rfl

theorem saveLink_readback {p : Placement} {base sp ra : Address} {s : Machine} {writes : List Region}
    (save : StackSave p base sp s writes) :
    mappedBytes (p.view (saveLinkState p base sp ra s)) (linkSlot sp) 8 = ra := by
  unfold saveLinkState
  rw [viewPut]
  exact mapped_saved_word p _ (linkSlot sp) ra save.contiguous

set_option maxHeartbeats 40000 in
theorem saveLink_outside {p : Placement} {base sp ra : Address} {s : Machine} {writes : List Region}
    (save : StackSave p base sp s writes) (address : Address)
    (apart : ∀ a, (stackRegion sp).Contains a → p.physical a ≠ p.physical address) :
    (p.view (saveLinkState p base sp ra s)).byteAt address = (p.view s).byteAt address := by
  have separate (i : Nat) (hi : i < 8) :
      p.physical address ≠ p.physical (linkSlot sp) + BitVec.ofNat 64 i := by
    rw [← save.contiguous i hi]
    exact Ne.symm (apart _ (save.span i hi))
  let a := staged base 1 (stackStep base 0 s (sp + (-16)))
  have old : p.view a = p.view s := by
    unfold a stackStep staged
    simp only [viewPut]
  have outside := Libp2p.VarintPut.RISCV64.patchWord_view_outside p
    a (p.physical (linkSlot sp)) ra address (fun i hi => Ne.symm (separate i hi))
  unfold saveLinkState
  rw [viewPut]
  exact outside.trans (congrArg (fun mapping => mapping.byteAt address) old)

set_option maxHeartbeats 40000 in
theorem readbackKept {p : Placement} {base sp ra out : Address} {s u : Machine} {writes : List Region}
    (save : StackSave p base sp s writes)
    (apart : ∀ a, (⟨out, 8⟩ : Region).Contains a →
      ∀ b, (stackRegion sp).Contains b → p.physical a ≠ p.physical b)
    (preserved : ∀ phys, ¬ByteEquality.RISCV64.OutputBacking p ⟨out, 8⟩ phys →
      u.mem[phys.toNat]? = (saveLinkState p base sp ra s).mem[phys.toNat]?) :
    extend_value false (mappedBytes (p.view u) (linkSlot sp) 8) = ra := by
  have mem : mappedBytes (p.view u) (linkSlot sp) 8 =
      mappedBytes (p.view (saveLinkState p base sp ra s)) (linkSlot sp) 8 := by
    apply mapped_equal
    intro i hi
    let b := linkSlot sp + BitVec.ofNat 64 i
    have inaccessible : ¬ByteEquality.RISCV64.OutputBacking p ⟨out, 8⟩ (p.physical b) := by
      rintro ⟨a, inside, same⟩
      exact apart a inside b (save.span i hi) same
    change (u.mem[(p.physical b).toNat]?).getD 0 =
      ((saveLinkState p base sp ra s).mem[(p.physical b).toNat]?).getD 0
    rw [preserved _ inaccessible]
  have sameWord : mappedBytes (p.view u) (linkSlot sp) 8 = ra :=
    mem.trans (saveLink_readback save)
  refine (congrArg (extend_value false) sameWord).trans ?_
  change ra.signExtend 64 = ra
  simp

end Libp2p.ByteComparison.RISCV64
