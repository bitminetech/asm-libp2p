import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
import Proofs.MplexEmitX86_64Digit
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


def DigitsInv (b : Word) (s : Cpu) (q : Request) (c : Cursor) (m : Mem) (done : Bool) (j : Nat) (v : Word) (t : Cpu) :=
  Stable (rest s q) (spills s) t.mem ∧ Agree (scratch s) m t.mem ∧ atDigit b s q c done j v t ∧
  read t.mem (frame s) = c.flags ∧ read t.mem (frame s+8) = q.id ∧ read t.mem (frame s+16) = 0

def digitAt (s : Cpu) (t : Cpu) (j : Nat) :=
  Mem.read t.mem (frame s+32+word j)

def DigitsRun (r : Rights) (b : Word) (s : Cpu) (q : Request) (c : Cursor) (a : Word) (i k : Nat) (t u : Cpu) :=
  Segment r b t (walk (fun r v => block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c r v [41, 42, 43, 44, 45, 46, 47]) a (frame s+32+word i) false k) u

private theorem nextDigit (e : Boundary r b s q initial) (c : Cursor) (m : Mem)
    (a : Word) (j : Nat) (v : Word) (t : Cpu) (bound : j < 20)
    (before : DigitsInv b s q c m false j v t) :
    ∃ y, DigitsRun r b s q c a j 1 t y ∧
      DigitsInv b s q c m (decide (v/10 = 0)) (j+1) (v/10) y ∧
      digitAt s y j = decimal v ∧ ∀ l < j, digitAt s y l = digitAt s t l := by
  obtain ⟨st,agree,ctrl,flags,wire,kind⟩ := before
  obtain ⟨y,run,ym,sy,post⟩ := digitStep e c a j v bound st ctrl
  have localD : scratch s (frame s+32+word j) :=
    .inl ⟨32+j,by omega,by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  unfold digitAt
  refine ⟨y,?_,⟨sy,?_,post,?_,?_,?_⟩,?_,?_⟩
  · unfold DigitsRun
    simp only [walk,List.append_nil]
    exact run
  · intro d hd
    have ne : d ≠ frame s+32+word j := fun eq => hd (eq.symm ▸ localD)
    rw [ym,Mem.read_write_ne _ _ _ _ ne]
    exact agree d hd
  · rw [ym]
    simpa [word] using (belowDigit s t.mem 0 j (by decide) bound (decimal v)).trans (by simpa [word] using flags)
  · rw [ym]; exact (belowDigit s t.mem 8 j (by decide) bound (decimal v)).trans wire
  · rw [ym]; exact (belowDigit s t.mem 16 j (by decide) bound (decimal v)).trans kind
  · rw [ym]; simp [Mem.write,Mem.read]
  · intro l lt
    rw [ym]; exact Mem.read_write_ne _ _ _ _ (byteOffset (frame s+32) lt (by omega))

theorem makeName (e : Boundary r b s q initial) (c : Cursor) (m : Mem)
    (start : DigitsInv b s q c m false 0 q.id t) :
    ∃ y, Segment r b t (decimalTrace (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c) (frame s) (name q).length) y ∧
      DigitsInv b s q c m true (name q).length 0 y ∧ named s q y := by
  have join : ∀ a j k t u w, DigitsRun r b s q c a j 1 t u →
      DigitsRun r b s q c (a+1) (j+1) k u w → DigitsRun r b s q c a j (k+1) t w := by
    intro a j k t u w one tail
    unfold DigitsRun at *
    simp only [walk,List.append_nil] at one
    rw [walk]
    rw [show frame s+32+word (j+1) = frame s+32+word j+1 by
      simp [word,BitVec.ofNat_add,BitVec.add_assoc]] at tail
    exact one.append tail
  obtain ⟨y,run,post,values,_⟩ := decimalRun (DigitsInv b s q c m) (digitAt s) (DigitsRun r b s q c)
    (nextDigit e c m) join 19 0 0 q.id t (by decide) (tenRange _) start
  refine ⟨y,?_,?_,?_⟩
  · simpa only [DigitsRun,decimalTrace,name,List.length_reverse,show word 0 = 0#64 by rfl,BitVec.add_zero] using run
  · simpa only [name,List.length_reverse,Nat.zero_add] using post
  · simpa only [named,digitAt,Nat.zero_add] using values

end Libp2p.MplexEmit.X86_64
