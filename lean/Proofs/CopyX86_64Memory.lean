import Proofs.CopyX86_64Call
import Proofs.VarintPutX86_64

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

end Libp2p.Copy.X86_64
