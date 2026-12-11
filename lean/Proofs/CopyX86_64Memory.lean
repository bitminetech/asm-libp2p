import Proofs.CopyX86_64Call
import Proofs.VarintPutX86_64
import Proofs.CopyLayout

namespace Libp2p.Copy.X86_64

open X86

theorem passFrame (wide : Bool) (m : Mem) (src dst addr : Val)
    (apart : ∀ i < passWidth wide, addr ≠ dst + BitVec.ofNat 64 i) :
    (passMemory wide m src dst).read addr = m.read addr := by
  cases wide
  · exact Mem.read_write_ne _ _ _ _ (by simpa using apart 0 (by decide))
  · apply Libp2p.VarintPut.X86_64.writeN_frame
    exact apart

theorem passesFrame (wide : Bool) (n : Nat) (m : Mem) (src dst addr : Val)
    (apart : ∀ i < passWidth wide * n, addr ≠ dst + BitVec.ofNat 64 i) :
    (passesMemory wide n m src dst).read addr = m.read addr := by
  induction n generalizing m src dst with
  | zero => rfl
  | succ n ih =>
    rw [passesMemory]
    let width := passWidth wide
    have rest : ∀ i < width * n, addr ≠ (dst + BitVec.ofNat 64 width) + BitVec.ofNat 64 i := by
      intro i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact apart _ (by change width * (n + 1) > width + i; rw [Nat.mul_succ]; omega)
    rw [ih _ _ _ rest]
    apply passFrame
    intro i hi
    exact apart _ (by change width * (n + 1) > i; rw [Nat.mul_succ]; omega)

theorem payloadFrame (m : Mem) (src dst addr : Val) (n : Nat)
    (apart : ∀ i < n, addr ≠ dst + BitVec.ofNat 64 i) :
    (payloadMemory m src dst n).read addr = m.read addr := by
  unfold payloadMemory
  rw [passesFrame false]
  · exact passesFrame true _ _ _ _ _ (fun i hi => apart i (by change i < 8 * (n / 8) at hi; omega))
  · intro i hi
    change i < 1 * (n % 8) at hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact apart _ (by omega)

theorem payloadReturnWord (m : Mem) (src dst stack : Val) (n : Nat)
    (separate : ∀ i < 8, ∀ j < n, stack + BitVec.ofNat 64 i ≠ dst + BitVec.ofNat 64 j) :
    (payloadMemory m src dst n).readSize .q stack = m.readSize .q stack :=
  Mem.readN_congr _ _ _ 8 (fun i hi => payloadFrame m src dst _ n (separate i hi))

theorem separatePasses (wide : Bool) (n : Nat) (base dst : Val)
    (apart : Separated base dst (passWidth wide * n)) :
    PassesSeparate wide base dst n := by
  induction n generalizing dst with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_, ih _ ?_⟩
    · intro i inCode j inWord
      exact apart i inCode j (by rw [Nat.mul_succ]; omega)
    · intro i inCode j inTail
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact apart i inCode _ (by rw [Nat.mul_succ]; omega)

theorem wordAddress (p : Val) (i : Nat) (fit : p.toNat + i < 2^64) :
    (p + BitVec.ofNat 64 i).toNat = p.toNat + i := by
  have bounded : i < 2^64 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded, Nat.mod_eq_of_lt fit]

theorem payloadRightsFromLayout {base : Val} {s : Cpu} {src dst count : Val}
    (layout : Layout (readJob s).toJob s.regs.rsi.toNat s.regs.rdx.toNat)
    (code : ∀ i < image.length, ¬Within s.regs.rdx.toNat (readJob s).stateExtent.toNat
      (base + BitVec.ofNat 64 i).toNat)
    (stack : ∀ i < 8, ¬Within s.regs.rdx.toNat (readJob s).stateExtent.toNat
      (s.regs.rsp + BitVec.ofNat 64 i).toNat)
    (planned : (callPlan s).2 = some (src, dst, count)) :
    PassesSeparate true base dst (count.toNat / 8) ∧
      PassesSeparate false base
        (dst + BitVec.ofNat 64 (8 * (count.toNat / 8))) (count.toNat % 8) ∧
      (payloadMemory s.mem src dst count.toNat).readSize .q s.regs.rsp = returnAddress s := by
  obtain ⟨r, resolved, _, dest, n⟩ := plan_ranges layout planned
  obtain ⟨_, included, _⟩ := resolved_bounds _ _ _ _ layout resolved
  have fit := (resolved_fit layout resolved).2
  rw [dest, n] at included fit
  have inState (j : Nat) (h : j < count.toNat) :
      Within s.regs.rdx.toNat (readJob s).stateExtent.toNat (dst + BitVec.ofNat 64 j).toNat := by
    rw [wordAddress _ _ (by omega)]
    exact included j h
  refine ⟨separatePasses true _ _ _ ?_, separatePasses false _ _ _ ?_, payloadReturnWord _ _ _ _ _ ?_⟩
  · intro i inCode j inWords eq
    apply code i inCode
    rw [eq]
    exact inState j (by change j < 8 * (count.toNat / 8) at inWords; omega)
  · intro i inCode j inBytes eq
    apply code i inCode
    rw [eq, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inState _ (by change j < 1 * (count.toNat % 8) at inBytes; omega)
  · intro i onStack j inStateRange eq
    apply stack i onStack
    rw [eq]
    exact inState j inStateRange

end Libp2p.Copy.X86_64
