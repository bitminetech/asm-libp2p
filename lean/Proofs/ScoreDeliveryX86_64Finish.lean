import Proofs.ScoreDeliveryX86_64Entry
import Proofs.ScoreDeliveryX86_64FirstBlock
import Proofs.ScoreDeliveryX86_64MeshBlock
namespace Libp2p.ScoreDelivery.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}

open BehaviourPenalty.X86_64 (Masked stickyBits)
open X86.SoftFloat

theorem first (e : Boundary r b s q) (act : active q) (h : Ready b s t q) :
    ∃ u, Segment r b t (firstTrace b s ++ if q.first = 0 then [] else firstBlock b s q) u ∧
      AtSite s u q (b+154) (firstMem s q) (firstFlags s q) := by
  obtain ⟨v,a,vh⟩ := toFirst e h
  by_cases z : q.first = 0
  · rw [if_pos z] at vh
    exact ⟨v,by simpa [z] using a,by simpa [firstMem,firstStep,firstFlags,z] using vh⟩
  rw [if_neg z] at vh
  obtain ⟨u,d,uh⟩ := firstAll e act vh
  exact ⟨u,by rw [if_neg z]; exact a.append d,by simp only [firstMem,firstStep,firstFlags,if_neg z]; exact uh⟩

theorem toMesh (e : Boundary r b s q) (act : active q)
    (h : AtSite s t q (b+154) (firstMem s q) (firstFlags s q)) :
    ∃ u, Segment r b t (meshTrace b s q) u ∧
      AtSite s u q (if inMesh q then b+165 else b+211) (firstMem s q) (firstFlags s q) := by
  obtain ⟨pc,live,mem,csr,ptr,topic,stack,two,held⟩ := h
  have im := loaded e (firstOwned s act)
  have gm := e.member
  have member := (meshFields e).1
  have good := firstGood e
  have j := e.c211
  simp [saved,Good] at pc two held j good
  by_cases z : q.membership &&& 2#64 = 0#64
  · let path : List (Fin 55) := [38, 39, 40]
    have all : Located b t path ∧ trace t path = meshTrace b s q ∧
        (∀ o ∈ meshTrace b s q, permits r o) ∧
        AtSite s (roll t path) q (if inMesh q then b+165 else b+211) (firstMem s q) (firstFlags s q) := by
      simp [path,AtSite,trace,Located,roll,effect,load,plus,test,permits,observationAt,
      instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.zero,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),Cpu.setXmm,Cpu.getXmm,
      BehaviourPenalty.X86_64.Masked,pc,live,mem,ptr,topic,stack,csr,saved,held,meshTrace,inMesh,im,gm,member,z,j,good,two]
    exact ⟨_,all.2.1 ▸ all.1.run e.code (all.2.1.symm ▸ all.2.2.1),all.2.2.2⟩
  · let path : List (Fin 55) := [38, 39, 40]
    have all : Located b t path ∧ trace t path = meshTrace b s q ∧
        (∀ o ∈ meshTrace b s q, permits r o) ∧
        AtSite s (roll t path) q (if inMesh q then b+165 else b+211) (firstMem s q) (firstFlags s q) := by
      simp [path,AtSite,trace,Located,roll,effect,load,plus,test,permits,observationAt,
      instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.zero,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),Cpu.setXmm,Cpu.getXmm,
      BehaviourPenalty.X86_64.Masked,pc,live,mem,ptr,topic,stack,csr,saved,held,meshTrace,inMesh,im,gm,member,z,j,good,two]
    exact ⟨_,all.2.1 ▸ all.1.run e.code (all.2.1.symm ▸ all.2.2.1),all.2.2.2⟩

theorem mesh (e : Boundary r b s q) (act : active q)
    (h : AtSite s t q (b+154) (firstMem s q) (firstFlags s q)) :
    ∃ u, Segment r b t (meshTrace b s q ++ if inMesh q then meshBlock b s q else []) u ∧
      AtSite s u q (b+211) (result s q) (flags .x86_64 raiseBits q s.mxcsr) := by
  obtain ⟨v,a,vh⟩ := toMesh e act h
  rw [result,reference,if_pos act,flags,if_pos act]
  by_cases z : inMesh q
  · rw [if_pos z] at vh
    obtain ⟨u,d,uh⟩ := meshAll e act vh
    refine ⟨u,by rw [if_pos z]; exact a.append d,?_⟩
    simp only [meshStep,z,if_true]
    exact uh
  rw [if_neg z] at vh
  refine ⟨v,by simpa [z] using a,?_⟩
  simp only [meshStep,if_neg z]
  exact vh

theorem endGood (e : Boundary r b s q) (act : active q) :
    Good (flags .x86_64 raiseBits q s.mxcsr) := by
  have g := firstGood e
  rw [flags,if_pos act]
  dsimp only
  split
  · exact (g.raise _).raise _
  exact g

theorem exit (e : Boundary r b s q) (act : active q)
    (h : AtSite s t q (b+211) (result s q) (flags .x86_64 raiseBits q s.mxcsr)) :
    ∃ u, Segment r b t (returnTrace b s) u ∧
      ABI s u ∧ u.regs.rax = 0 ∧ u.mem = result s q ∧ u.mxcsr = flags .x86_64 raiseBits q s.mxcsr := by
  obtain ⟨pc,live,mem,csr,ptr,topic,stack,two,held⟩ := h
  have st := preserved s q
  have im := loaded e st
  have returnWord : (result s q).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp :=
    st.read (fun a i w => (e.separate a w).2.1 i)
  have ok := e.canonicalRet
  have good := endGood e act
  simp [ret,saved,Good] at pc held ok good
  let path : List (Fin 55) := [53, 54]
  have all : Located b t path ∧ trace t path = returnTrace b s ∧
      (∀ o ∈ returnTrace b s, permits r o) ∧
      ABI s (roll t path) ∧ (roll t path).regs.rax = 0 ∧ (roll t path).mem = result s q ∧ (roll t path).mxcsr = flags .x86_64 raiseBits q s.mxcsr := by
    simp [path,AtSite,trace,Located,roll,effect,load,plus,test,permits,observationAt,
    instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.zero,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,
    OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
    (show Value.trunc .d 0#64 = 0#64 by decide),Cpu.setXmm,Cpu.getXmm,
    BehaviourPenalty.X86_64.Masked,pc,live,mem,ptr,topic,stack,csr,saved,held,returnTrace,ABI,returnWord,ok,e.readReturn,im,good]
  exact ⟨_,all.2.1 ▸ all.1.run e.code (all.2.1.symm ▸ all.2.2.1),all.2.2.2⟩

end Libp2p.ScoreDelivery.X86_64
