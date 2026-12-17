import Proofs.ShellCloseARM64WindowsMemory
namespace Libp2p.ShellClose.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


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

def paired (s : State) :=
  (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)

def initial (s : State) := (paired s).write64 (frame s+16) (context s)

theorem pairOK (s : State) : Stable (body s) s.mem (paired s) := by
  have h := Stable.refl (body s) s.mem
  refine (h.word (p:=frame s) (v:=s.readReg64 .x29) ?_).word ?_
  · exact fun _ a => (subrange (n:=8) 0 (by decide) (by simpa using a))
  · exact fun _ a => (subrange 8 (by decide) a)

theorem initOK (s : State) : Stable (body s) s.mem (initial s) :=
  (pairOK s).word (fun _ hit => slice (k:=16) (by decide) hit)

theorem first (s : State) : Good s s.mem (initial s) := by
  refine ⟨localOnly (initOK s),fun x hx => (initOK s).2.2.2 _ (fun h => hx (Or.inl h)),?_⟩
  have h1 := skipWord (frame s) 0 8 (by decide) (by decide) (by decide)
  have h2 := skipWord (frame s) 0 16 (by decide) (by decide) (by decide)
  have h3 := skipWord (frame s) 8 16 (by decide) (by decide) (by decide)
  simp [word] at h1 h2 h3
  simp [saved,initial,paired,h1,h2,h3,readWordWrite]

theorem enter (e : Boundary b s) :
    ∃ u, Single b s (enterTrace b s) u ∧
      StateAt b s 32 (counts store (initial s) (context s)) u ∧ cursor 24 (context s+40) 0 u ∧
      Good s (counts store s.mem (context s)) (counts store (initial s) (context s)) := by
  have h32 : Fits (context s) (size s).toNat (context s+32) 8 :=
    ⟨32,by have := e.header;omega,rfl⟩
  have h96 : Fits (context s) (size s).toNat (context s+96) 8 :=
    ⟨96,by have := e.header;omega,rfl⟩
  have g1 := (first s).word (v:=0) e h32
  have g2 := g1.word (v:=0) e h96
  have w32 := access e (first s).stable h32
  have w96 := access e g1.stable h96
  have im3 := loaded e g1.stable
  have im4 := loaded e g2.stable
  have al := PeerEvict.ARM64.spAlignedOf s e.stackAlignment
  have aligned : (frame s).toNat % 16 = 0 := by
    have := e.stackAlignment
    have := e.stackExtent
    simp [frame,BitVec.toNat_sub]
    omega
  have fa := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) aligned
  have im1 := loaded e (localOnly (pairOK s))
  have im2 := loaded e (first s).stable
  have w0 := (e.scratch 0 (by decide)).2
  have w8 := (e.scratch 8 (by decide)).2
  have w16 := (pairOK s).2.2.1 (frame s+16) 8
  rw [(show s.mem.canWrite (frame s+16) 8 = true from (e.scratch 16 (by decide)).2)] at w16
  simp [frame,word,store,initial,paired,context,State.spAligned,Reg.x0,Reg.x29,Reg.lr,State.readReg64,
    RegFile.read,BitVec.sub_eq_add_neg,BitVec.add_assoc] at al fa im1 im2 im3 im4 g2 w0 w8 w16 w32 w96
  apply execute (xs:=enterPath)
  simp only [StateAt]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,noneSocket,
    enterPath,enterTrace,context,frame,initial,counts,
    cursor,BitVec.sub_eq_add_neg,e.start,e.running,e.code,g2,
    im3,im4,w32,w96,al,fa,
    im1,im2,paired,w0,w8,w16]
  all_goals
    intro j lo hi
    have g4 : j ≠ 4#5 := by intro hz;subst j;revert lo hi;decide
    have g6 : j ≠ 6#5 := by intro hz;subst j;revert lo hi;decide
    have g7 : j ≠ 7#5 := by intro hz;subst j;revert lo hi;decide
    have g29 : j ≠ 29#5 := by intro hz;subst j;revert lo hi;decide
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert lo hi;decide
    simp [RegFile.write,g4,g6,g7,g29,g30]

end Libp2p.ShellClose.ARM64.Windows
