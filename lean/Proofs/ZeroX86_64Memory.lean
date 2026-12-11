import Proofs.ZeroX86_64Finish
import Proofs.CopyX86_64Memory

namespace Libp2p.Zero.X86_64

open X86

theorem passFrame (wide : Bool) (m : Mem) (dst addr : Val)
    (apart : ∀ i < width wide, addr ≠ dst + BitVec.ofNat 64 i) :
    (storeZero wide m dst).read addr = m.read addr := by
  cases wide
  · exact Mem.read_write_ne _ _ _ _ (by simpa using apart 0 (by decide))
  · apply Libp2p.VarintPut.X86_64.writeN_frame
    exact apart

theorem passesFrame (wide : Bool) (n : Nat) (m : Mem) (dst addr : Val)
    (apart : ∀ i < width wide * n, addr ≠ dst + BitVec.ofNat 64 i) :
    (storeMany wide n m dst).read addr = m.read addr := by
  induction n generalizing m dst with
  | zero => rfl
  | succ n ih =>
    rw [storeMany]
    let width := width wide
    have rest : ∀ i < width * n, addr ≠ (dst + BitVec.ofNat 64 width) + BitVec.ofNat 64 i := by
      intro i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact apart _ (by change width * (n + 1) > width + i; rw [Nat.mul_succ]; omega)
    rw [ih _ _ rest]
    apply passFrame
    intro i hi
    exact apart _ (by change width * (n + 1) > i; rw [Nat.mul_succ]; omega)

def payload (m : Mem) (dst : Val) (n words : Nat) : Mem :=
  storeMany false (n - words * 8) (storeMany true words m dst)
    (dst + BitVec.ofNat 64 (8 * words))

theorem payloadFrame (m : Mem) (dst addr : Val) (n words : Nat) (bound : words * 8 ≤ n)
    (apart : ∀ i < n, addr ≠ dst + BitVec.ofNat 64 i) :
    (payload m dst n words).read addr = m.read addr := by
  unfold payload
  rw [passesFrame false]
  · exact passesFrame true _ _ _ _ (fun i hi => apart i (by change i < 8 * words at hi; omega))
  · intro i hi
    change i < 1 * (n - words * 8) at hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact apart _ (by omega)

theorem payloadReturnWord (m : Mem) (dst stack : Val) (n words : Nat) (bound : words * 8 ≤ n)
    (apart : ∀ i < 8, ∀ j < n, stack + BitVec.ofNat 64 i ≠ dst + BitVec.ofNat 64 j) :
    (payload m dst n words).readSize .q stack = m.readSize .q stack :=
  Mem.readN_congr _ _ _ 8 (fun i hi => payloadFrame m dst _ n words bound (apart i hi))

end Libp2p.Zero.X86_64
