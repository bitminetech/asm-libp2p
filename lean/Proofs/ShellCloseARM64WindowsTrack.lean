import Proofs.ShellClosePosition
import Proofs.ShellCloseARM64WindowsNative
namespace Libp2p.ShellClose.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


theorem apartIn {a p : Word} {i j : Nat} (hi : i+8 < 2^64) (hj : j+8 < 2^64)
    (gap : i+8 ≤ j ∨ j+8 ≤ i) (h : Contains (p+word i) 8 a) : ¬Contains (p+word j) 8 a := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := h
  rintro ⟨⟨y,hy⟩,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega

def Track (s : State) (lo : Nat) (m : Memory) :=
  ∀ j, j+8 ≤ (size s).toNat → Needed lo j →
    m.read64 (context s+word j) = s.mem.read64 (context s+word j)

theorem untouched {i j : Nat} (v : Word)
    (hi : i+8 ≤ (size s).toNat) (hj : j+8 ≤ (size s).toNat)
    (gap : i+8 ≤ j ∨ j+8 ≤ i) :
    (store m (context s+word i) v).read64 (context s+word j) =
      m.read64 (context s+word j) :=
  unchanged (fun _ hit => apartIn (Nat.lt_of_le_of_lt hj (size s).isLt)
    (Nat.lt_of_le_of_lt hi (size s).isLt) gap.symm hit)

theorem afterCounts (e : Boundary b s) :
    Track s (index (context s) (context s+40)) (counts store s.mem (context s)) := by
  intro j hj need
  have off : index (context s) (context s+40) = 40 := index_eq _ 40 (by decide)
  rw [off] at need
  unfold Needed at need
  have := e.header
  unfold counts
  exact (untouched (i:=96) _ (by omega) hj (by omega)).trans
    (untouched (i:=32) _ (by omega) hj (by omega))

theorem Track.next {p d : Word} {k : Nat} (h : Track s (index (context s) p) m)
    (span : Span (context s) (size s).toNat p d (k+1)) :
    m.read64 p = s.mem.read64 p ∧
    Track s (index (context s) (advance p d (k+1))) (invalidate store d m p) := by
  obtain ⟨i,rfl,fit,here,tail⟩ := span.info (size s).isLt
  refine ⟨h i fit here,?_⟩
  intro j hj need
  obtain ⟨old,sep,more⟩ := tail j need
  have prior := (untouched (m:=m) noneSocket fit hj sep).trans (h j hj old)
  unfold invalidate
  split
  · exact prior
  · rename_i hd
    obtain ⟨safe,apart⟩ := more hd
    rw [show context s+word i+16 = context s+word (i+16) by simp [word,BitVec.ofNat_add,BitVec.add_assoc]]
    exact (untouched (i:=i+16) 0 safe hj apart).trans prior

theorem readAgree (e : Boundary b s) (h : Good s m n)
    {p : Word} (fit : Fits (context s) (size s).toNat p 8) :
    n.read64 p = m.read64 p := by
  have same (j : Nat) (hj : j < 8) : n.read8 (p+word j) = m.read8 (p+word j) := by
    simp only [Memory.read8,h.same _ (separateBody e fit _ ⟨⟨j,hj⟩,rfl⟩)]
  simp only [Memory.read64]
  have eq0 := same 0 (by decide)
  have eq1 := same 1 (by decide)
  have eq2 := same 2 (by decide)
  have eq3 := same 3 (by decide)
  have eq4 := same 4 (by decide)
  have eq5 := same 5 (by decide)
  have eq6 := same 6 (by decide)
  have eq7 := same 7 (by decide)
  simp [word] at eq0 eq1 eq2 eq3 eq4 eq5 eq6 eq7
  simp [eq0,eq1,eq2,eq3,eq4,eq5,eq6,eq7]

theorem trackHeader (e : Boundary b s) (h : Good s m n)
    {lo : Nat} (g : Track s lo m) : Header s n ∧ n.read64 (context s+72) = started s := by
  have eq (j : Nat) (hj : j+8 ≤ (size s).toNat) (need : Needed lo j) :
      n.read64 (context s+word j) = s.mem.read64 (context s+word j) := by
    have fit : Fits (context s) (size s).toNat (context s+word j) 8 := ⟨j,hj,rfl⟩
    exact (readAgree e h fit).trans (g j hj need)
  have := e.header
  have q8 := eq 8 (by omega) (by simp [Needed])
  have q24 := eq 24 (by omega) (by simp [Needed])
  have q72 := eq 72 (by omega) (by simp [Needed])
  have q88 := eq 88 (by omega) (by simp [Needed])
  refine ⟨⟨?_,q24,q88⟩,q72⟩
  unfold capacity word
  rw [BitVec.ofNat_toNat]
  exact q8

end Libp2p.ShellClose.ARM64.Windows
