import Proofs.MeshRemoveX86_64Memory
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


structure Entered (b : Word) (s t : Cpu) : Prop where
  ip : t.rip = b+13056
  live : t.ms = none
  stk : t.regs.rsp = frame s
  mem : t.mem = spills b s
  saved : ScoreMeshLeave.X86_64.saved t = ScoreMeshLeave.X86_64.saved s
  cell : t.regs.rdi = s.regs.rdi
  topic : t.regs.rsi = s.regs.rsi
  now : t.regs.rdx = s.regs.rdx
  scoring : t.regs.rcx = s.regs.rcx
  flags : t.mxcsr = s.mxcsr

theorem beginHeader (e : Boundary r b s q) :
    ∃ t, Segment r b s (before b s) t ∧ Entered b s t := by
  have w0 := (e.stack 0 (by decide)).2
  have w1 := (e.stack 8 (by decide)).2
  have w2 := (e.stack 16 (by decide)).2
  have i1 := loaded e (widen (first s) (fun _ => Or.inl))
  have i2 := loaded e (widen (pair s) (fun _ => Or.inl))
  simp [ptr,arg,write,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc] at w0 w1 w2 i1 i2
  let path : List (Fin 14) := [0,1,2,3]
  have run : Located b s path ∧ trace s path = before b s ∧
      (∀ o ∈ before b s, permits r o) := by
    simp [path,Located,roll,trace,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,spills,frame,
      ptr,arg,count,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,permits,before,e.codeImage,e.entry,e.live,e.target,w0,w1,w2,i1,i2]
    exact e.target
  refine ⟨_,run.2.1 ▸ run.1.run e.code (run.2.1.symm ▸ run.2.2),?_⟩
  constructor
  all_goals simp [path,Located,roll,trace,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,spills,frame,
      ptr,arg,count,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,permits,e.live,e.entry,ScoreMeshLeave.X86_64.saved]

end Libp2p.MeshRemove.X86_64
