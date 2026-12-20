import Proofs.RpcPartialBuffers

namespace Libp2p.RpcPartial
open Arm64

def AtBytes (m : Memory) (x : Word) : List UInt8 → Prop
  | [] => True
  | b :: bs => m.read8 x = b.toBitVec ∧ AtBytes m (x+1) bs

theorem covers.succ {x y : Word} {n : Nat} (h : covers (x+1) n y) :
    covers x (n+1) y := covers.slice (i:=1) h (by omega)

theorem AtBytes.congr {m u : Memory} {x : Word} {bs : List UInt8}
    (data : AtBytes m x bs) (same : Unchanged m u x bs.length) : AtBytes u x bs := by
  induction bs generalizing x with
  | nil => trivial
  | cons b bs ih =>
    rw [AtBytes] at data ⊢
    exact ⟨(same _ ⟨0,Nat.succ_pos _,by simp [word]⟩).trans data.1,
      ih data.2 (fun _ h => same _ h.succ)⟩

structure Copyable (read write : Word → Prop) (m : Memory) (x y : Word) (bs : List UInt8) : Prop where
  bytes : AtBytes m x bs
  small : bs.length < 2^64
  permitted : ∀ a, covers x bs.length a → read a
  writable : ∀ a, covers y bs.length a → write a
  apart : disjoint x bs.length y bs.length

theorem covers.head {b : UInt8} {bs : List UInt8} (x : Word) : covers x (b::bs).length x :=
  ⟨0,Nat.succ_pos _,by simp [word]⟩

theorem Copyable.next {read write : Word → Prop} {m : Memory} {x y : Word} {b : UInt8} {bs : List UInt8}
    (h : Copyable read write m x y (b::bs)) :
    Copyable read write (m.write8 y b.toBitVec) (x+1) (y+1) bs := by
  have data := h.bytes
  rw [AtBytes] at data
  refine ⟨AtBytes.congr data.2 ?_,
    Nat.lt_of_succ_lt h.small,fun _ a => h.permitted _ a.succ,fun _ a => h.writable _ a.succ,
    fun _ ha hb => h.apart _ ha.succ hb.succ⟩
  intro a ha
  have ne : a ≠ y := fun e => h.apart a ha.succ (e.symm ▸ covers.head _)
  simp [Memory.read8,Memory.write8,ne]

end Libp2p.RpcPartial
