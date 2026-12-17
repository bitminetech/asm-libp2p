import Proofs.ShellInitARM64WindowsFixed
import Proofs.ShellInitARM64WindowsCall
namespace Libp2p.ShellInit.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}
open ShellLayout (Params valid rounded stride pollOffset entriesOffset)

def cached (_b : Word) (s : State) :=
  if valid (params s) then
    ShellLayout.ARM64.writeLayout (initial s) (layout s) (params s) (required (params s))
  else initial s

theorem unchanged {p q v : Word} (sep : ∀ a, Contains p 8 a → ¬Contains q 8 a) :
    (m.write64 q v).read64 p = m.read64 p := by
  have st : Stable (Contains q 8) m m := Stable.refl _ _
  exact fixed (st.word (fun _ h => h)) sep

theorem apart {a p : Word} {i j : Nat} (hi : i+8 ≤ 80) (hj : j+8 ≤ 80)
    (gap : i+8 ≤ j ∨ j+8 ≤ i) (h : Contains (p+word i) 8 a) : ¬Contains (p+word j) 8 a := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := h
  rintro ⟨⟨y,hy⟩,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega

theorem skipWord (p : Word) (i j : Nat) (hi : i+8 ≤ 80) (hj : j+8 ≤ 80)
    (gap : i+8 ≤ j ∨ j+8 ≤ i) (m : Memory) (v : Word) :
    (m.write64 (p+word j) v).read64 (p+word i) = m.read64 (p+word i) :=
  unchanged (fun _ hit => apart hi hj gap hit)

theorem cacheOK (b : Word) (s : State) : Stable (body s) s.mem (cached b s) := by
  have h := initOK s
  unfold cached
  split
  · unfold ShellLayout.ARM64.writeLayout
    refine Stable.word ?_ ?_
    rotate_left
    · intro x hit
      apply slice (p:=frame s) (n:=8) (k:=72) (by decide)
      simpa [layout,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using hit
    refine Stable.word ?_ ?_
    rotate_left
    · intro x hit
      apply slice (p:=frame s) (n:=8) (k:=64) (by decide)
      simpa [layout,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using hit
    refine Stable.word ?_ ?_
    rotate_left
    · intro x hit
      apply slice (p:=frame s) (n:=8) (k:=56) (by decide)
      simpa [layout,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using hit
    refine Stable.word ?_ ?_
    rotate_left
    · intro x hit
      apply slice (p:=frame s) (n:=8) (k:=48) (by decide)
      simpa [layout,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using hit
    refine Stable.word ?_ ?_
    rotate_left
    · intro x hit
      apply slice (p:=frame s) (n:=8) (k:=40) (by decide)
      simpa [layout,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using hit
    refine Stable.word ?_ ?_
    rotate_left
    · intro x hit
      apply slice (p:=frame s) (n:=8) (k:=32) (by decide)
      simpa [layout,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using hit
    exact h
  · exact h

theorem values (b : Word) (s : State) (ok : valid (params s)) :
    Values s (cached b s) := by
  rw [cached,if_pos ok]
  unfold Values ShellLayout.ARM64.writeLayout
  have h0_8 := skipWord (layout s) 0 8 (by decide) (by decide) (by decide)
  simp [word] at h0_8
  have h0_16 := skipWord (layout s) 0 16 (by decide) (by decide) (by decide)
  simp [word] at h0_16
  have h0_24 := skipWord (layout s) 0 24 (by decide) (by decide) (by decide)
  simp [word] at h0_24
  have h0_32 := skipWord (layout s) 0 32 (by decide) (by decide) (by decide)
  simp [word] at h0_32
  have h0_40 := skipWord (layout s) 0 40 (by decide) (by decide) (by decide)
  simp [word] at h0_40
  have h8_16 := skipWord (layout s) 8 16 (by decide) (by decide) (by decide)
  simp [word] at h8_16
  have h8_24 := skipWord (layout s) 8 24 (by decide) (by decide) (by decide)
  simp [word] at h8_24
  have h8_32 := skipWord (layout s) 8 32 (by decide) (by decide) (by decide)
  simp [word] at h8_32
  have h8_40 := skipWord (layout s) 8 40 (by decide) (by decide) (by decide)
  simp [word] at h8_40
  have h16_24 := skipWord (layout s) 16 24 (by decide) (by decide) (by decide)
  simp [word] at h16_24
  have h16_32 := skipWord (layout s) 16 32 (by decide) (by decide) (by decide)
  simp [word] at h16_32
  have h16_40 := skipWord (layout s) 16 40 (by decide) (by decide) (by decide)
  simp [word] at h16_40
  have h24_32 := skipWord (layout s) 24 32 (by decide) (by decide) (by decide)
  simp [word] at h24_32
  have h24_40 := skipWord (layout s) 24 40 (by decide) (by decide) (by decide)
  simp [word] at h24_40
  have h32_40 := skipWord (layout s) 32 40 (by decide) (by decide) (by decide)
  simp [word] at h32_40
  simp [word,h0_8,h0_16,h0_24,h0_32,h0_40,h8_16,h8_24,h8_32,h8_40,h16_24,h16_32,h16_40,h24_32,h24_40,h32_40,readWordWrite]

theorem recover (b : Word) (s : State) :
    (cached b s).read64 (frame s+16) = context s ∧ (cached b s).read64 (frame s) = s.readReg64 .x29 ∧ (cached b s).read64 (frame s+8) = s.readReg64 .lr := by
  have h0_8 := skipWord (frame s) 0 8 (by decide) (by decide) (by decide)
  simp [word] at h0_8
  have h0_16 := skipWord (frame s) 0 16 (by decide) (by decide) (by decide)
  simp [word] at h0_16
  have h0_32 := skipWord (frame s) 0 32 (by decide) (by decide) (by decide)
  simp [word] at h0_32
  have h0_40 := skipWord (frame s) 0 40 (by decide) (by decide) (by decide)
  simp [word] at h0_40
  have h0_48 := skipWord (frame s) 0 48 (by decide) (by decide) (by decide)
  simp [word] at h0_48
  have h0_56 := skipWord (frame s) 0 56 (by decide) (by decide) (by decide)
  simp [word] at h0_56
  have h0_64 := skipWord (frame s) 0 64 (by decide) (by decide) (by decide)
  simp [word] at h0_64
  have h0_72 := skipWord (frame s) 0 72 (by decide) (by decide) (by decide)
  simp [word] at h0_72
  have h8_16 := skipWord (frame s) 8 16 (by decide) (by decide) (by decide)
  simp [word] at h8_16
  have h8_32 := skipWord (frame s) 8 32 (by decide) (by decide) (by decide)
  simp [word] at h8_32
  have h8_40 := skipWord (frame s) 8 40 (by decide) (by decide) (by decide)
  simp [word] at h8_40
  have h8_48 := skipWord (frame s) 8 48 (by decide) (by decide) (by decide)
  simp [word] at h8_48
  have h8_56 := skipWord (frame s) 8 56 (by decide) (by decide) (by decide)
  simp [word] at h8_56
  have h8_64 := skipWord (frame s) 8 64 (by decide) (by decide) (by decide)
  simp [word] at h8_64
  have h8_72 := skipWord (frame s) 8 72 (by decide) (by decide) (by decide)
  simp [word] at h8_72
  have h16_32 := skipWord (frame s) 16 32 (by decide) (by decide) (by decide)
  simp [word] at h16_32
  have h16_40 := skipWord (frame s) 16 40 (by decide) (by decide) (by decide)
  simp [word] at h16_40
  have h16_48 := skipWord (frame s) 16 48 (by decide) (by decide) (by decide)
  simp [word] at h16_48
  have h16_56 := skipWord (frame s) 16 56 (by decide) (by decide) (by decide)
  simp [word] at h16_56
  have h16_64 := skipWord (frame s) 16 64 (by decide) (by decide) (by decide)
  simp [word] at h16_64
  have h16_72 := skipWord (frame s) 16 72 (by decide) (by decide) (by decide)
  simp [word] at h16_72
  unfold cached
  split <;> simp [layout,ShellLayout.ARM64.writeLayout,initial,saved,readWordWrite,BitVec.add_assoc,h0_8,h0_16,h0_32,h0_40,h0_48,h0_56,h0_64,h0_72,h8_16,h8_32,h8_40,h8_48,h8_56,h8_64,h8_72,h16_32,h16_40,h16_48,h16_56,h16_64,h16_72]

end Libp2p.ShellInit.ARM64.Windows
