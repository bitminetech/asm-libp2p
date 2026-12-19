import Proofs.MeshRemoveX86_64Data
import Proofs.ScoreMeshLeaveX86_64Equal
import Proofs.HeapFreeX86_64Memory
namespace Libp2p.MeshRemove.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5100000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




variable {m n : Mem}


theorem finish {v : Cpu} (e : Boundary r b s q) (h : Entered b s t)
    (abi : ScoreMeshLeave.X86_64.ABI t v)
    (zero : v.regs.rax = 0) (mem : v.mem = ScoreMeshLeave.X86_64.result t q.departure)
    (flags : ScoreMeshLeave.X86_64.FlagsResult t v q.departure) :
    ∃ u, Segment r b v (after b s) u ∧ ABI s u ∧ u.regs.rax = 0 ∧
      u.mem = result b s q ∧ u.mxcsr = ScoreMeshLeave.X86_64.finalFlags s.mxcsr q.departure := by
  obtain ⟨ip,stk,live,env⟩ := abi
  rw [resume h] at ip
  rw [h.stk] at stk
  have same := env.trans h.saved
  have fp : v.mxcsr = ScoreMeshLeave.X86_64.finalFlags s.mxcsr q.departure := h.flags ▸ flags
  have out : v.mem = scored b s q := by
    simpa only [ScoreMeshLeave.X86_64.result,scored,h.mem,h.cell,ptr] using mem
  have c := pop1 e (phase1 b s q)
  have d := pop2 e (phase1 b s q)
  have a1 := loaded e (full (phase1 b s q))
  have a2 := loaded e (full (phase2 b s q))
  have a3 := loaded e (full (phase3 b s q))
  have r1 := (e.stack 8 (by decide)).1
  have r2 := (e.stack 16 (by decide)).1
  have member := memberRead e
  have mesh := countRead e
  have safe := preservedRet e
  have can := e.canonicalRet
  have rc := e.countRead
  have wc := e.countWrite
  have wm := e.memberWrite
  have rm := e.member
  simp [frame,ptr,arg,count,read,ret,write,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,
    equation,cleared,remaining] at stk c d a2 a3 r1 r2 member mesh safe can rm wm rc wc
  let path : List (Fin 14) := [4,5,6,7,8,9,10,11,12,13]
  have all : Located b v path ∧ trace v path = after b s ∧
      (∀ o ∈ after b s, permits r o) ∧ ABI s (roll v path) ∧
      (roll v path).regs.rax = 0 ∧ (roll v path).mem = result b s q ∧
      (roll v path).mxcsr = ScoreMeshLeave.X86_64.finalFlags s.mxcsr q.departure := by
    simp [path,Located,roll,trace,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,spills,frame,
      ptr,arg,count,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,permits,after,ABI,ScoreMeshLeave.X86_64.ABI,ScoreMeshLeave.X86_64.ret,
      equation,cleared,remaining,zero,ip,live,stk,out,c,d,a1,a2,a3,r2,r1,rm,wm,rc,wc,
      member,mesh,safe,can,e.readReturn,fp]
    exact same
  exact ⟨_,all.2.1 ▸ all.1.run e.code (all.2.1.symm ▸ all.2.2.1),all.2.2.2⟩

end Libp2p.MeshRemove.X86_64
