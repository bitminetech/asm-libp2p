import Proofs.MplexEmitDigits
import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
import Proofs.MplexEmitX86_64Words
namespace Libp2p.MplexEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.X86_64 (Stable readStored)
open StreamQueue.X86_64 (weaken self)

variable {r : Rights} {b : Word} {s t u : Cpu} {q : Request} {initial : Cursor}
  {m n : Mem} {rs : List Record} {z : Spot} {P : Word → Prop}

def targetBytes (s : Cpu) (q : Request) := Region (dst s) (span q)
theorem byteStable (u : Stable P m n) {x : Word} (hx : P x) (v : BitVec 8) :
    Stable P m (n.write x v) := by
  intro y hy
  have ne : y ≠ x := fun eq => hy (eq.symm ▸ hx)
  rw [Mem.read_write_ne _ _ _ _ ne,u _ hy]


theorem outRest (s : Cpu) (q : Request) : ∀ x, targetBytes s q x → rest s q x :=
  fun _ h => .inr (.inr (.inr (.inr h)))

theorem outStack (e : Boundary r b s q initial) (d : Stable (targetBytes s q) m n)
    (k : Nat) (hi : k+8 ≤ 200) :
    read n (frame s+word k) = read m (frame s+word k) :=
  readAside (sameCells d) (fun _ h y => e.stackApart _ (stackStore s k hi _ h) (.inr (.inr y)))

theorem outByte (e : Boundary r b s q initial) (d : Stable (targetBytes s q) m n)
    {x : Word} (hx : localBytes s x) :
    Mem.read n x = Mem.read m x :=
  d _ (fun h => e.stackApart _ (.inl hx) (.inr (.inr h)))

theorem byteAppend (m : Mem) (d : Word) (xs ys : List (BitVec 8)) :
    YamuxHeader.X86_64.writeBytes m d (xs ++ ys) =
    YamuxHeader.X86_64.writeBytes (YamuxHeader.X86_64.writeBytes m d xs) (d+word xs.length) ys := by
  induction xs generalizing d m with
  | nil => simp [YamuxHeader.X86_64.writeBytes,word]
  | cons x xs ih =>
    simp only [List.cons_append,YamuxHeader.X86_64.writeBytes,List.length_cons,ih,word,BitVec.ofNat_add,
      BitVec.ofNat_one,BitVec.add_assoc,show (1 : Word) = 1#64 by rfl,BitVec.add_comm (1#64)]

theorem Agree.bytesAt (h : Agree P m n) (d : Word) (xs : List (BitVec 8)) :
    Agree P (YamuxHeader.X86_64.writeBytes m d xs) (YamuxHeader.X86_64.writeBytes n d xs) := by
  induction xs generalizing d m n with
  | nil => exact h
  | cons x xs ih => exact ih (h.byte d x) (d+1)

theorem stackByteAt (e : Boundary r b s q initial) {x : Word} (hx : localBytes s x) :
    r.read x 1 := by
  obtain ⟨j,hj,rfl⟩ := hx
  exact (e.stackByte j hj).1

theorem outputByteAt (e : Boundary r b s q initial) {x : Word} (hx : targetBytes s q x) :
    r.write x 1 := by
  obtain ⟨j,hj,rfl⟩ := hx
  exact e.outputWrite j 1 (by omega)

end Libp2p.MplexEmit.X86_64
