import Proofs.ChunkTakeARM64Memory
import Proofs.MplexEmitDigits
import Proofs.MplexEmitARM64Words
namespace Libp2p.MplexEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open StreamReset.ARM64 (widen thenWrite)
open VarintLength.ARM64 (ambient)

variable {b : Word} {s t u : State} {q : Request} {initial : Cursor}
  {m n : Memory} {rs : List Record} {z : Spot} {P : Word → Prop}

def targetBytes (s : State) (q : Request) := Contains (dst s) (span q)
open ChunkTake.ARM64 (byteStable)

theorem outRest (s : State) (q : Request) : ∀ x, targetBytes s q x → rest s q x :=
  fun _ h => .inr (.inr (.inr (.inr h)))

theorem outStack (e : Boundary b s q initial) (d : Stable (targetBytes s q) m n)
    (k : Nat) (hi : k+8 ≤ 208) :
    Memory.read64 n (frame s+word k) = Memory.read64 m (frame s+word k) :=
  readAside (sameCells d) (fun _ h y => e.stackApart _ (stackStore s k hi _ h) (.inr (.inr y)))

theorem outByte (e : Boundary b s q initial) (d : Stable (targetBytes s q) m n)
    {x : Word} (hx : localBytes s x) :
    Memory.read8 n x = Memory.read8 m x :=
  d.read8 _ (fun h => e.stackApart _ (.inl hx) (.inr (.inr h)))

theorem byteAppend (m : Memory) (d : Word) (xs ys : List (BitVec 8)) :
    Memory.writeBytes m d (xs ++ ys) =
    Memory.writeBytes (Memory.writeBytes m d xs) (d+word xs.length) ys := by
  induction xs generalizing d m with
  | nil => simp [Memory.writeBytes,word]
  | cons x xs ih =>
    simp only [List.cons_append,Memory.writeBytes,List.length_cons,ih,word,BitVec.ofNat_add,
      BitVec.ofNat_one,BitVec.add_assoc,show (1 : Word) = 1#64 by rfl,BitVec.add_comm (1#64)]

theorem Agree.bytesAt (h : Agree P m n) (d : Word) (xs : List (BitVec 8)) :
    Agree P (Memory.writeBytes m d xs) (Memory.writeBytes n d xs) := by
  induction xs generalizing d m n with
  | nil => exact h
  | cons x xs ih => exact ih (h.byte d x) (d+1)

theorem stackByteAt (e : Boundary b s q initial) {x : Word} (hx : localBytes s x) :
    s.mem.canRead x 1 = true := by
  obtain ⟨j,rfl⟩ := hx
  exact (e.stackByte j.val j.isLt).1

theorem outputByteAt (e : Boundary b s q initial) {x : Word} (hx : targetBytes s q x) :
    s.mem.canWrite x 1 = true := by
  obtain ⟨j,rfl⟩ := hx
  exact e.outputWrite j.val 1 (by omega)

end Libp2p.MplexEmit.ARM64
