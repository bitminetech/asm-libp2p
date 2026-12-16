import Proofs.GSPushX86_64Probe

namespace Libp2p.GSPush.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem runTag (e : Boundary r b s q)  :
    ∃ u, Segment r b s (tagPhase b s q) u ∧
      Probe s u (if q.tag >>> 32 = 1 then b+24 else b+139) ∧ u.regs.rax = record s.regs.rdi q := by
  let path : List (Fin 41) := [0, 1, 2, 3, 4, 5, 6]

  have gc := peerCell e.valid s.regs.rdi 0 (by decide) (by decide)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at gc
  have gr := (grantCell e gc).1
  have pr := e.peerRead
  have can : canonical (b+139#64) = true := e.c139
  have pe := e.fields.peer
  have tag := e.fields.tag
  have addr : word q.peer + s.regs.rdi = s.regs.rdi + word q.peer := BitVec.add_comm ..
  simp [record,read,word,HeapFree.word] at gr pe tag addr pr
  have all : Located b s path ∧ trace s path = tagPhase b s q ∧
      (∀ o ∈ tagPhase b s q, permits r o) ∧
      Probe s (roll s path) (if q.tag >>> 32 = 1 then b+24 else b+139) ∧ (roll s path).regs.rax = record s.regs.rdi q := by
    by_cases h : q.tag >>> 32 = 1#64 <;>
    simp [path,tagPhase,trace,Located,roll,effect,plus,store,load,shiftRight,branch,cmp,zero,
      ShellSize.X86_64.multiplied,permits,observationAt,instructions,sites,offsets,Kept,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,read,write,e.codeImage,e.entry,e.live,
      e.c139,e.c112,e.c116,e.canonicalNext,over,PeerEvict.X86_64.zeroCompare,
      HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,
      slot,record,word,HeapFree.word,chunk,BitVec.add_assoc,Probe,gr,pe,tag,addr,pr,can,h]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.GSPush.X86_64
