import Proofs.HeapAllocX86_64Memory
namespace Libp2p.HeapAlloc.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 45000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}

variable {k j pos : Nat}


def seq (d g h : Val) (t : Cpu) : List (Fin 62) → Cpu
  | [] => t
  | j::js => seq d g h (effectWith d g h j t) js

theorem seq_back (t : Cpu) (xs : List (Fin 62)) :
    seq (-37) (-34) (-64) t xs = roll t xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons j js ih => exact ih _

theorem incOrder (k : Nat) : word k + 1#64 = word (k+1) := (BitVec.ofNat_add ..).symm

theorem decOrder (k : Nat) : word (k+1) - 1#64 = word k := by
  rw [←incOrder,BitVec.add_sub_cancel]

theorem hiFalse (h : k ≤ q.top) (v : Valid q) :
    ((decide ((word q.capacity).toNat ≤ (word (2^k)).toNat)) &&
      !decide (word (2^k) = word q.capacity)) = false := by
  have := atCapacity v h
  simp [word] at this
  apply Bool.eq_iff_iff.mpr
  simp [←BitVec.toNat_inj]
  omega

end Libp2p.HeapAlloc.X86_64
