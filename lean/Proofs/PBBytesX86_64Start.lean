import Proofs.PBBytesX86_64Memory
namespace Libp2p.PBBytes.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 45000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}

theorem runstartTrace (e : Boundary r b s q) :
    ∃ u, Segment r b s (startTrace b s) u ∧ Held s u q (b+22) (source (arg s) q) (dest (input s) q) q.key ∧
      u.mem = s.mem ∧ Stable (owned s q) s.mem u.mem := by
  let path : List (Fin 40) := [0, 1, 2, 3, 4, 5]
  obtain ⟨field,_,src,dst⟩ := e.fields
  have hf := e.field
  have hd := e.dst
  have hs := e.src
  simp [read,ptr] at field src dst hf hd hs
  have all : Located b s path ∧ trace s path = startTrace b s ∧
      (∀ o ∈ startTrace b s, permits r o) ∧
      Held s (roll s path) q (b+22) (source (arg s) q) (dest (input s) q) q.key ∧
      (roll s path).mem = s.mem := by
    simp [path,startTrace,Held,word,address,Preserved,Kept,trace,Located,roll,ptr,arg,input,out,source,dest,Request.key,
      effect,effectWith,load,shiftLeft,shiftRight,cmp,branch,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      e.c22,e.c52,e.c62,e.c92,e.c102,e.c125,testSmall,OnStreamClose.X86_64.logic_e,
      ShellSize.X86_64.trunc_quad,field,src,dst,hf,hd,hs]
  obtain ⟨loc,tr,ok,held,mem⟩ := all
  exact ⟨_,tr ▸ loc.run e.code (tr.symm ▸ ok),held,mem,by rw [mem]; exact initial s q⟩

end Libp2p.PBBytes.X86_64
