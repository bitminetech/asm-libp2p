import Proofs.MplexEmitARM64Digit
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


def DigitsInv (b : Word) (s : State) (q : Request) (c : Cursor) (m : Memory) (done : Bool) (j : Nat) (v : Word) (t : State) :=
  Stable (rest s q) (spills s) t.mem ∧ Agree (scratch s) m t.mem ∧ atDigit b s q c done j v t

def digitAt (s : State) (t : State) (j : Nat) :=
  Memory.read8 t.mem (frame s+96+word j)

def DigitsRun (b : Word) (s : State) (q : Request) (c : Cursor) (a : Word) (i k : Nat) (t u : State) :=
  Segment b t (walk (fun r v => block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c r v [36, 37, 38, 39, 40, 41, 42]) a (frame s+96+word i) false k) u

private theorem nextDigit (e : Boundary b s q initial) (c : Cursor) (m : Memory)
    (a : Word) (j : Nat) (v : Word) (t : State) (bound : j < 20)
    (before : DigitsInv b s q c m false j v t) :
    ∃ y, DigitsRun b s q c a j 1 t y ∧
      DigitsInv b s q c m (decide (v/10 = 0)) (j+1) (v/10) y ∧
      digitAt s y j = decimal v ∧ ∀ l < j, digitAt s y l = digitAt s t l := by
  obtain ⟨st,agree,ctrl⟩ := before
  obtain ⟨y,run,ym,sy,post⟩ := digitStep e c a j v bound st ctrl
  have localD : scratch s (frame s+96+word j) :=
    .inl ⟨⟨96+j,by omega⟩,by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  unfold digitAt
  refine ⟨y,?_,⟨sy,?_,post⟩,?_,?_⟩
  · unfold DigitsRun
    simp only [walk,List.append_nil]
    exact run
  · intro d hd
    have ne : d ≠ frame s+96+word j := fun eq => hd (eq.symm ▸ localD)
    rw [ym,PeerEvict.ARM64.cellByteWrite _ _ _ _ ne]
    exact agree d hd
  · rw [ym]
    simp [Memory.read8,Memory.write8]
  · intro l lt
    have ne := byteOffset (frame s+96) lt (by omega)
    rw [ym]
    simp only [Memory.read8,Memory.write8,if_neg ne]

theorem makeName (e : Boundary b s q initial) (c : Cursor) (m : Memory)
    (start : DigitsInv b s q c m false 0 q.id t) :
    ∃ y, Segment b t (decimalTrace (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c) (frame s) (name q).length) y ∧
      DigitsInv b s q c m true (name q).length 0 y ∧ named s q y := by
  have join : ∀ a j k t u w, DigitsRun b s q c a j 1 t u →
      DigitsRun b s q c (a+1) (j+1) k u w → DigitsRun b s q c a j (k+1) t w := by
    intro a j k t u w one tail
    unfold DigitsRun at *
    simp only [walk,List.append_nil] at one
    rw [walk]
    rw [show frame s+96+word (j+1) = frame s+96+word j+1 by
      simp [word,BitVec.ofNat_add,BitVec.add_assoc]] at tail
    exact one.append tail
  obtain ⟨y,run,post,values,_⟩ := decimalRun (DigitsInv b s q c m) (digitAt s) (DigitsRun b s q c)
    (nextDigit e c m) join 19 0 0 q.id t (by decide) (tenRange _) start
  refine ⟨y,?_,?_,?_⟩
  · simpa only [DigitsRun,decimalTrace,name,List.length_reverse,show word 0 = 0#64 by rfl,BitVec.add_zero] using run
  · simpa only [name,List.length_reverse,Nat.zero_add] using post
  · simpa only [named,digitAt,Nat.zero_add] using values

end Libp2p.MplexEmit.ARM64
