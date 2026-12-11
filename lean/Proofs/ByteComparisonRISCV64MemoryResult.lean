import Proofs.ByteComparisonRISCV64Matched
import Proofs.ByteComparisonRISCV64Unequal

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (GPR)
open Libp2p.VarintPut.RISCV64 (patchWord)
open ByteEquality.RISCV64 (descriptorWord snapshot)

def expectedMemory (p : Placement) (out : Address) (scratch : Machine) (result : Option Bool) :=
  match result with
  | none => scratch.mem
  | some equal => (patchWord scratch (p.physical out) (if equal then 1 else 0)).mem

theorem outcome_view {p : Placement} {s t : Machine} {job left right : Address}
    (d : readJob p s job = readJob p t job)
    (leftRead : ∀ i < (readJob p s job).leaf.leftExtent.toNat,
      (p.view s).byteAt (left + BitVec.ofNat 64 i) = (p.view t).byteAt (left + BitVec.ofNat 64 i))
    (rightRead : ∀ i < (readJob p s job).leaf.rightExtent.toNat,
      (p.view s).byteAt (right + BitVec.ofNat 64 i) = (p.view t).byteAt (right + BitVec.ofNat 64 i)) :
    outcome p s job left right = outcome p t job left right := by
  have data (base : Address) (n : Nat)
      (same : ∀ i < n, (p.view s).byteAt (base + BitVec.ofNat 64 i) =
        (p.view t).byteAt (base + BitVec.ofNat 64 i)) :
      snapshot p s base n = snapshot p t base n := by
    unfold snapshot
    congr 1
    apply Array.ext
    · simp
    · intro i first second
      simp only [Array.getElem_ofFn]
      exact congrArg UInt8.ofBitVec (same i (by simpa using first))
  unfold outcome
  rw [← d]
  unfold outcomeOf
  have sameLeft := data left _ leftRead
  have sameRight := data right _ rightRead
  have compareSame (j : Job) (l l' r r' : ByteArray)
      (hl : l = l') (hr : r = r') (ls : l.size = j.leftExtent) (ls' : l'.size = j.leftExtent)
      (rs : r.size = j.rightExtent) (rs' : r'.size = j.rightExtent) :
      evaluate j l r ls rs = evaluate j l' r' ls' rs' := by
    cases hl
    cases hr
    rfl
  exact compareSame _ _ _ _ _ sameLeft sameRight _ _ _ _

theorem expectedMemory_congr (p : Placement) (out : Address) {s t : Machine}
    (same : s.mem = t.mem) (result : Option Bool) :
    expectedMemory p out s result = expectedMemory p out t result := by
  cases result
  · exact same
  · exact Libp2p.VarintPut.RISCV64.patchWord_mem_congr s t _ _ same

theorem expectedMemory_outside (p : Placement) (out : Address) (s : Machine)
    (span : Span ⟨out, 8⟩ out 8)
    (contiguous : ∀ i < 8, p.physical (out + BitVec.ofNat 64 i) = p.physical out + BitVec.ofNat 64 i)
    (result : Option Bool) (address : Address)
    (outside : ¬ByteEquality.RISCV64.OutputBacking p ⟨out, 8⟩ address) :
    (expectedMemory p out s result)[address.toNat]? = s.mem[address.toNat]? := by
  cases result
  · rfl
  · rename_i eq
    have go (indices : List Nat) (bounded : ∀ i ∈ indices, i < 8) (initial : Machine) :
        (indices.foldl (fun m i => Libp2p.VarintPut.RISCV64.patchByte m
          (p.physical out + BitVec.ofNat 64 i)
          (((if eq then 1 else 0 : Address) >>> (8 * i)).setWidth 8)) initial).mem[address.toNat]? =
          initial.mem[address.toNat]? := by
      induction indices generalizing initial with
      | nil => rfl
      | cons i tail ih =>
        have hi := bounded i (by simp)
        have separate : p.physical out + BitVec.ofNat 64 i ≠ address := by
          rw [← contiguous i hi]
          exact fun same => outside ⟨_, span i hi, same⟩
        have separateNat : (p.physical out + BitVec.ofNat 64 i).toNat ≠ address.toNat :=
          fun same => separate (BitVec.eq_of_toNat_eq same)
        simp only [List.foldl_cons]
        rw [ih (fun j hj => bounded j (by simp [hj]))]
        simp only [Libp2p.VarintPut.RISCV64.patchByte, Std.ExtHashMap.getElem?_insert, beq_iff_eq, if_neg separateNat]
    exact go (List.range 8) (by intro i hi; simpa using hi) s

end Libp2p.ByteComparison.RISCV64
