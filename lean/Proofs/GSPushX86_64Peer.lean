import Proofs.GSPushX86_64Tag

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



theorem runFlags (e : Boundary r b s q) (h : Probe s t (b+24))
    (peer : t.regs.rax = record s.regs.rdi q) :
    ∃ u, Segment r b t (flagsPhase b s q) u ∧
      Probe s u (if q.flags &&& 2#64 = 0#64 then b+139 else b+37) ∧ u.regs.rax = record s.regs.rdi q := by
  let path : List (Fin 41) := [7, 8, 9]
  obtain ⟨ip,live,mem,regs,sp,pt,ar⟩ := h
  have gr := (grantCell e (peerCell e.valid s.regs.rdi 72 (by decide) (by decide))).1
  have data := e.fields.flags
  have can : canonical (b+139#64) = true := e.c139
  simp [read,slot,record,word,HeapFree.word,BitVec.add_assoc] at gr data peer ip sp
  have all : Located b t path ∧ trace t path = flagsPhase b s q ∧
      (∀ o ∈ flagsPhase b s q, permits r o) ∧
      Probe s (roll t path) (if q.flags &&& 2#64 = 0#64 then b+139 else b+37) ∧ (roll t path).regs.rax = record s.regs.rdi q := by
    by_cases test : q.flags &&& 2#64 = 0#64 <;>
    simp [path,flagsPhase,trace,Located,roll,effect,plus,store,load,shiftRight,branch,cmp,zero,
      ShellSize.X86_64.multiplied,permits,observationAt,instructions,sites,offsets,Kept,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,read,write,e.codeImage,e.entry,e.live,
      e.c139,e.c112,e.c116,e.canonicalNext,over,PeerEvict.X86_64.zeroCompare,
      HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,
      slot,record,word,HeapFree.word,chunk,BitVec.add_assoc,Probe,gr,data,can,peer,ip,live,mem,sp,pt,ar,test]
      <;> exact regs
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem runPeer (e : Boundary r b s q) (h : Probe s t (b+37))
    (peer : t.regs.rax = record s.regs.rdi q) :
    ∃ u, Segment r b t (peerPhase b s q) u ∧
      Probe s u (if q.outbound = 18446744073709551615#64 then b+139 else b+47) ∧ u.regs.rcx = q.outbound := by
  let path : List (Fin 41) := [10, 11, 12]
  obtain ⟨ip,live,mem,regs,sp,pt,ar⟩ := h
  have gr := (grantCell e (peerCell e.valid s.regs.rdi 80 (by decide) (by decide))).1
  have data := e.fields.outbound
  have can : canonical (b+139#64) = true := e.c139
  simp [read,slot,record,word,HeapFree.word,BitVec.add_assoc] at gr data peer ip sp
  have all : Located b t path ∧ trace t path = peerPhase b s q ∧
      (∀ o ∈ peerPhase b s q, permits r o) ∧
      Probe s (roll t path) (if q.outbound = 18446744073709551615#64 then b+139 else b+47) ∧ (roll t path).regs.rcx = q.outbound := by
    by_cases test : q.outbound = 18446744073709551615#64 <;>
    simp [path,peerPhase,trace,Located,roll,effect,plus,store,load,shiftRight,branch,cmp,zero,
      ShellSize.X86_64.multiplied,permits,observationAt,instructions,sites,offsets,Kept,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,read,write,e.codeImage,e.entry,e.live,
      e.c139,e.c112,e.c116,e.canonicalNext,over,PeerEvict.X86_64.zeroCompare,
      HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,
      slot,record,word,HeapFree.word,chunk,BitVec.add_assoc,Probe,gr,data,can,peer,ip,live,mem,sp,pt,ar,test]
      <;> exact regs
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.GSPush.X86_64
