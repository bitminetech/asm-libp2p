import Proofs.ShellCloseARM64WindowsSwitch
namespace Libp2p.ShellClose.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


theorem Good.stackChange {old : Memory} (h : Good s old m)
    (st : Stable (body s) m n) (sv : saved s n) : Good s old n := by
  refine ⟨thenWrite h.stable (localOnly st),?_,sv⟩
  intro x hx
  exact (st.2.2.2 _ (fun hit => hx (Or.inl hit))).trans (h.same x hx)

def stash (s : State) (m : Memory) (p count d : Word) :=
  store (store (store m (frame s+24) p) (frame s+32) count) (frame s+40) d

def Cached (s : State) (m : Memory) (p count d : Word) :=
  m.read64 (frame s+24) = p ∧
  m.read64 (frame s+32) = count ∧
  m.read64 (frame s+40) = d

theorem caching (s : State) (m : Memory) (p count d : Word) :
    Cached s (stash s m p count d) p count d := by
  have skip24_32 := skipWord (frame s) 24 32 (by decide) (by decide) (by decide)
  simp [word] at skip24_32
  have skip24_40 := skipWord (frame s) 24 40 (by decide) (by decide) (by decide)
  simp [word] at skip24_40
  have skip32_40 := skipWord (frame s) 32 40 (by decide) (by decide) (by decide)
  simp [word] at skip32_40
  simp [Cached,stash,store,skip24_32,skip24_40,skip32_40,readWordWrite]

theorem scratch24 (s : State) : ∀ x, Contains (frame s+24) 8 x → body s x := by
  exact fun _ hit => slice (k:=24) (by decide) hit

theorem scratch32 (s : State) : ∀ x, Contains (frame s+32) 8 x → body s x := by
  exact fun _ hit => slice (k:=32) (by decide) hit

theorem scratch40 (s : State) : ∀ x, Contains (frame s+40) 8 x → body s x := by
  exact fun _ hit => slice (k:=40) (by decide) hit

theorem Good.stashOK {old : Memory} (h : Good s old m) (p count d : Word) :
    Good s old (stash s m p count d) := by
  have st : Stable (body s) m m := Stable.refl _ _
  have st1 := st.word (v:=p) (scratch24 s)
  have st2 := st1.word (v:=count) (scratch32 s)
  have st3 := st2.word (v:=d) (scratch40 s)
  refine h.stackChange st3 ?_
  have prior := h.save
  unfold saved at prior
  have skip0_24 := skipWord (frame s) 0 24 (by decide) (by decide) (by decide)
  simp [word] at skip0_24
  have skip0_32 := skipWord (frame s) 0 32 (by decide) (by decide) (by decide)
  simp [word] at skip0_32
  have skip0_40 := skipWord (frame s) 0 40 (by decide) (by decide) (by decide)
  simp [word] at skip0_40
  have skip8_24 := skipWord (frame s) 8 24 (by decide) (by decide) (by decide)
  simp [word] at skip8_24
  have skip8_32 := skipWord (frame s) 8 32 (by decide) (by decide) (by decide)
  simp [word] at skip8_32
  have skip8_40 := skipWord (frame s) 8 40 (by decide) (by decide) (by decide)
  simp [word] at skip8_40
  have skip16_24 := skipWord (frame s) 16 24 (by decide) (by decide) (by decide)
  simp [word] at skip16_24
  have skip16_32 := skipWord (frame s) 16 32 (by decide) (by decide) (by decide)
  simp [word] at skip16_32
  have skip16_40 := skipWord (frame s) 16 40 (by decide) (by decide) (by decide)
  simp [word] at skip16_40
  simpa [saved,stash,store,skip0_24,skip0_32,skip0_40,skip8_24,skip8_32,skip8_40,skip16_24,skip16_32,skip16_40] using prior

end Libp2p.ShellClose.ARM64.Windows
