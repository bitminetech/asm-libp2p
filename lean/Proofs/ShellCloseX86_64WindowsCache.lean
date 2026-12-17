import Proofs.ShellCloseX86_64WindowsSwitch
namespace Libp2p.ShellClose.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


theorem Good.stackChange {old : Mem} (h : Good s old m)
    (st : Stable (body s) m n) (sv : saved s n) : Good s old n := by
  refine ⟨thenWrite h.stable (localOnly st),?_,sv⟩
  intro x hx
  exact (st _ (fun hit => hx (Or.inl hit))).trans (h.same x hx)

def stash (s : Cpu) (m : Mem) (p count d : Word) :=
  store (store (store m (frame s+40) p) (frame s+48) count) (frame s+56) d

def Cached (s : Cpu) (m : Mem) (p count d : Word) :=
  m.readSize .q (frame s+40) = p ∧
  m.readSize .q (frame s+48) = count ∧
  m.readSize .q (frame s+56) = d

theorem caching (s : Cpu) (m : Mem) (p count d : Word) :
    Cached s (stash s m p count d) p count d := by
  have skip40_48 := skipWord (frame s) 40 48 (by decide) (by decide) (by decide)
  simp [word] at skip40_48
  have skip40_56 := skipWord (frame s) 40 56 (by decide) (by decide) (by decide)
  simp [word] at skip40_56
  have skip48_56 := skipWord (frame s) 48 56 (by decide) (by decide) (by decide)
  simp [word] at skip48_56
  simp [Cached,stash,store,skip40_48,skip40_56,skip48_56,readStored]

theorem scratch40 (s : Cpu) : ∀ x, Region (frame s+40) 8 x → body s x := by
  rw [show frame s+40 = link s+word 48 by simp [link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]]
  exact fun _ hit => slice (k:=48) (by decide) hit

theorem scratch48 (s : Cpu) : ∀ x, Region (frame s+48) 8 x → body s x := by
  rw [show frame s+48 = link s+word 56 by simp [link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]]
  exact fun _ hit => slice (k:=56) (by decide) hit

theorem scratch56 (s : Cpu) : ∀ x, Region (frame s+56) 8 x → body s x := by
  rw [show frame s+56 = link s+word 64 by simp [link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]]
  exact fun _ hit => slice (k:=64) (by decide) hit

theorem Good.stashOK {old : Mem} (h : Good s old m) (p count d : Word) :
    Good s old (stash s m p count d) := by
  have st : Stable (body s) m m := fun _ _ => rfl
  have st1 := st.word (v:=p) (scratch40 s)
  have st2 := st1.word (v:=count) (scratch48 s)
  have st3 := st2.word (v:=d) (scratch56 s)
  refine h.stackChange st3 ?_
  have prior := h.save
  unfold saved at prior
  have skip32_40 := skipWord (frame s) 32 40 (by decide) (by decide) (by decide)
  simp [word] at skip32_40
  have skip32_48 := skipWord (frame s) 32 48 (by decide) (by decide) (by decide)
  simp [word] at skip32_48
  have skip32_56 := skipWord (frame s) 32 56 (by decide) (by decide) (by decide)
  simp [word] at skip32_56
  simpa [saved,stash,store,skip32_40,skip32_48,skip32_56] using prior

theorem inside (s : Cpu) : ∀ x, Region (link s) 40 x → body s x := by
  rintro x ⟨j,hj,rfl⟩
  exact ⟨j,by omega,rfl⟩

theorem above (s : Cpu) (j : Nat) (lo : 32 ≤ j) (hi : j+8 ≤ 72)
    (h : Stable (Region (link s) 40) m n) :
    n.readSize .q (frame s+word j) = m.readSize .q (frame s+word j) := by
  apply fixed h
  rintro a ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
  have shift : frame s = link s + word 8 := by simp [link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rw [shift] at eq
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega

theorem Good.homeOK {old : Mem} (h : Good s old m)
    (st : Stable (Region (link s) 40) m n) : Good s old n :=
  h.stackChange (widen st (inside s)) ((above s 32 (by decide) (by decide) st).trans h.save)

theorem Cached.homeOK {p count d : Word} (h : Cached s m p count d)
    (st : Stable (Region (link s) 40) m n) : Cached s n p count d :=
  ⟨(above s 40 (by decide) (by decide) st).trans h.1,
    (above s 48 (by decide) (by decide) st).trans h.2.1,
    (above s 56 (by decide) (by decide) st).trans h.2.2⟩

theorem pushOK (s : Cpu) (m : Mem) (pc : Word) :
    Stable (Region (link s) 40) m (m.writeSize .q (link s) pc) := by
  apply (show Stable (Region (link s) 40) m m from fun _ _ => rfl).word
  rintro x ⟨j,hj,rfl⟩
  exact ⟨j,by omega,rfl⟩

end Libp2p.ShellClose.X86_64.Windows
