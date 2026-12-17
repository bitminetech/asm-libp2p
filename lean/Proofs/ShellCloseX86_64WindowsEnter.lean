import Proofs.ShellCloseX86_64WindowsMemory
namespace Libp2p.ShellClose.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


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

def initial (s : Cpu) := s.mem.writeSize .q (frame s+32) (context s)

theorem initOK (s : Cpu) : Stable (body s) s.mem (initial s) := by
  have h : Stable (body s) s.mem s.mem := fun _ _ => rfl
  apply h.word
  have shift : frame s+32 = link s+word 40 := by
    simp [link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rw [shift]
  exact fun _ hit => slice (k:=40) (by decide) hit

theorem fullMask (v : Word) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

theorem first (s : Cpu) : Good s s.mem (initial s) := by
  refine ⟨localOnly (initOK s),fun x hx => (initOK s) _ (fun h => hx (Or.inl h)),?_⟩
  exact readStored _ _ _

theorem enter (e : Boundary r b s) :
    ∃ u, Single r b s (enterTrace b s) u ∧
      StateAt b s 36 (counts store (initial s) (context s)) u ∧ cursor 24 (context s+40) 0 u ∧
      Good s (counts store s.mem (context s)) (counts store (initial s) (context s)) := by
  have h32 : Fits (context s) (size s).toNat (context s+32) 8 :=
    ⟨32,by have := e.header;omega,rfl⟩
  have h96 : Fits (context s) (size s).toNat (context s+96) 8 :=
    ⟨96,by have := e.header;omega,rfl⟩
  have g1 := (first s).word (v:=0) e h32
  have g2 := g1.word (v:=0) e h96
  have w32 := access e h32
  have w96 := access e h96
  have im3 := loaded e g1.stable
  have im4 := loaded e g2.stable
  have im := loaded e (first s).stable
  have spill := (e.scratch 32 (by decide)).2
  simp [frame,word,store,initial,context,BitVec.sub_eq_add_neg,BitVec.add_assoc] at im im3 im4 g2 spill w32 w96
  apply execute (xs:=enterPath) e
  simp only [StateAt]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,noneSocket,enterPath,enterTrace,context,
    frame,initial,counts,cursor,BitVec.sub_eq_add_neg,e.start,
    e.running,e.codeImage,g2,im3,im4,w32,
    w96,im,spill]

end Libp2p.ShellClose.X86_64.Windows
