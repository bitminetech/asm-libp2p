import Proofs.ShellInitX86_64WindowsFixed
import Proofs.ShellInitX86_64WindowsCall
namespace Libp2p.ShellInit.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}
open ShellLayout (Params valid rounded stride pollOffset entriesOffset)

def cached (b : Word) (s : Cpu) :=
  if valid (params s) then
    ShellLayout.X86_64.writeLayout (initial s b) (layout s) (params s) (required (params s))
  else initial s b

theorem unchanged {p q v : Word} (sep : ∀ a, Region p 8 a → ¬Region q 8 a) :
    (m.writeSize .q q v).readSize .q p = m.readSize .q p := by
  have st : Stable (Region q 8) m m := fun _ _ => rfl
  exact fixed (st.word (fun _ h => h)) sep

theorem apart {a p : Word} {i j : Nat} (hi : i+8 ≤ 80) (hj : j+8 ≤ 80)
    (gap : i+8 ≤ j ∨ j+8 ≤ i) (h : Region (p+word i) 8 a) : ¬Region (p+word j) 8 a := by
  obtain ⟨x,hx,rfl⟩ := h
  rintro ⟨y,hy,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega

theorem skipWord (p : Word) (i j : Nat) (hi : i+8 ≤ 80) (hj : j+8 ≤ 80)
    (gap : i+8 ≤ j ∨ j+8 ≤ i) (m : Mem) (v : Word) :
    (m.writeSize .q (p+word j) v).readSize .q (p+word i) = m.readSize .q (p+word i) :=
  unchanged (fun _ hit => apart hi hj gap hit)

theorem cacheOK (b : Word) (s : Cpu) : Stable (body s) s.mem (cached b s) := by
  have h := initOK s b
  unfold cached
  split
  · unfold ShellLayout.X86_64.writeLayout
    refine Stable.word ?_ ?_
    rotate_left
    · intro x hit
      apply slice (p:=link s) (n:=8) (k:=48) (by decide)
      simpa [layout,link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using hit
    refine Stable.word ?_ ?_
    rotate_left
    · intro x hit
      apply slice (p:=link s) (n:=8) (k:=40) (by decide)
      simpa [layout,link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using hit
    refine Stable.word ?_ ?_
    rotate_left
    · intro x hit
      apply slice (p:=link s) (n:=8) (k:=32) (by decide)
      simpa [layout,link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using hit
    refine Stable.word ?_ ?_
    rotate_left
    · intro x hit
      apply slice (p:=link s) (n:=8) (k:=24) (by decide)
      simpa [layout,link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using hit
    refine Stable.word ?_ ?_
    rotate_left
    · intro x hit
      apply slice (p:=link s) (n:=8) (k:=16) (by decide)
      simpa [layout,link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using hit
    refine Stable.word ?_ ?_
    rotate_left
    · intro x hit
      apply slice (p:=link s) (n:=8) (k:=8) (by decide)
      simpa [layout,link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using hit
    exact h
  · exact h

theorem values (b : Word) (s : Cpu) (ok : valid (params s)) :
    Values s (cached b s) := by
  rw [cached,if_pos ok]
  unfold Values ShellLayout.X86_64.writeLayout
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
  simp [word,h0_8,h0_16,h0_24,h0_32,h0_40,h8_16,h8_24,h8_32,h8_40,h16_24,h16_32,h16_40,h24_32,h24_40,h32_40,readStored]

theorem recover (b : Word) (s : Cpu) :
    (cached b s).readSize .q (frame s+48) = context s := by
  have linkOk : (initial s b).readSize .q (frame s + 48) = context s := by
    have rel : frame s + 48 = link s + word 56 := by
      simp [link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    unfold initial
    rw [unchanged (m:=saved s) (p:=frame s+48) (q:=link s) (v:=resume b) ?_,saved,readStored]
    rw [rel]
    intro x hx
    simpa [word] using apart (p:=link s) (i:=56) (j:=0) (by decide) (by decide) (by decide) hx
  have linkOk' : (initial s b).readSize .q (frame s + 48#64) = context s := linkOk
  have h48_0 := skipWord (frame s) 48 0 (by decide) (by decide) (by decide)
  simp [word] at h48_0
  have h48_8 := skipWord (frame s) 48 8 (by decide) (by decide) (by decide)
  simp [word] at h48_8
  have h48_16 := skipWord (frame s) 48 16 (by decide) (by decide) (by decide)
  simp [word] at h48_16
  have h48_24 := skipWord (frame s) 48 24 (by decide) (by decide) (by decide)
  simp [word] at h48_24
  have h48_32 := skipWord (frame s) 48 32 (by decide) (by decide) (by decide)
  simp [word] at h48_32
  have h48_40 := skipWord (frame s) 48 40 (by decide) (by decide) (by decide)
  simp [word] at h48_40
  unfold cached
  split <;> simp [layout,ShellLayout.X86_64.writeLayout,readStored,BitVec.add_assoc,linkOk',h48_0,h48_8,h48_16,h48_24,h48_32,h48_40]

end Libp2p.ShellInit.X86_64.Windows
