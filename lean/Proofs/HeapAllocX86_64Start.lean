import Proofs.HeapAllocX86_64Back
namespace Libp2p.HeapAlloc.X86_64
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

variable {k j pos : Nat}

theorem runStart (e : Boundary r b s q) :
    ∃ u, Segment r b s (record b s q (.start)) u ∧ Sizing b s u q 6 := by
  let path : List (Fin 62) := [0, 1, 2, 3]
  have req := e.fields.request
  have ar := e.readArg
  have value6 : Value.trunc .d 6#64 = 6#64 := by decide +kernel
  have value64 : Value.trunc .d 64#64 = 64#64 := by decide +kernel
  simp [-Nat.not_lt,-Nat.not_le,-not_and,ptr,arg,out,word,Kept,read,write,ret] at req ar value6 value64
  have all : Located b s path ∧ trace s path = record b s q (.start) ∧
      (∀ o ∈ record b s q (.start), permits r o) ∧
      Sizing b s (roll s path) q 6 := by
    simp [path,record,Loop,Frame,Seeking,Sizing,word,Preserved,Kept,trace,Located,roll,ptr,arg,out,
      effect,effectWith,load,shiftRight,cmp,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,read,write,e.codeImage,e.entry,e.live,
      e.c21,e.c58,e.c61,e.c95,e.c145,e.c209,e.c232,geFlag,aboveFlag,OnStreamClose.X86_64.eqFlag,
      OnStreamClose.X86_64.neFlag,ShellSize.X86_64.trunc_quad,
      BitVec.add_assoc,head,HeapFree.head,req,ar,value6,value64]
  obtain ⟨loc,tr,ok,held⟩ := all
  exact ⟨_,tr ▸ loc.run e.code (tr.symm ▸ ok),held⟩

end Libp2p.HeapAlloc.X86_64
