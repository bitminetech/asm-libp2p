import Proofs.GSPushX86_64Release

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



def Filled (s t : Cpu) (q : Request) :=
  t.regs.rax = stream s.regs.rdi q ∧ t.regs.rcx = q.queued+q.length ∧
  t.regs.rdx = q.heap.offset ∧ t.regs.r9 = link s.regs.rdi q

theorem prepare (e : Boundary r b s q) (ok : accept q)
    (h : Probe s t (b+83)) (chosen : Selected s t q) :
    ∃ u, Segment r b t (chunkPhase b s q ++ if q.tail = -1 then emptyPhase b else fullPhase b) u ∧
      Probe s u (b+116) ∧ Filled s u q := by
  obtain ⟨ip,live,mem,regs,sp,pt,ar⟩ := h
  obtain ⟨st,qu⟩ := chosen
  have gl := (grantCell e (chunkCell e.valid s.regs.rdi)).1
  have gt := (grantCell e (streamCell e.valid ok.1 s.regs.rdi 96 (by decide) (by decide))).1
  have ch := e.fields.heap.1
  have len := e.fields.length ok
  have tl := e.fields.tail ok
  have c1 : canonical (b+112#64) = true := e.c112
  have c2 : canonical (b+116#64) = true := e.c116
  have addLink : q.tail + s.regs.rdi = s.regs.rdi + q.tail := BitVec.add_comm ..
  simp [read,slot,chunk,BitVec.add_assoc] at ip sp gl gt ch len tl
  by_cases test : q.tail = -1
  · rw [if_pos test]
    let path : List (Fin 41) := [21, 22, 23, 24, 25, 26, 27, 30]
    have test' : q.tail = 18446744073709551615#64 := test
    have all : Located b t path ∧ trace t path = (chunkPhase b s q ++ emptyPhase b) ∧
        (∀ o ∈ (chunkPhase b s q ++ emptyPhase b), permits r o) ∧
        Probe s (roll t path) (b+116) ∧ Filled s (roll t path) q := by
      simp [path,chunkPhase,emptyPhase,trace,Located,roll,effect,plus,store,load,shiftRight,branch,cmp,zero,
        ShellSize.X86_64.multiplied,permits,observationAt,instructions,sites,offsets,Kept,
        Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
        Cpu.undefBit,Value.writeView,ret,read,write,e.codeImage,e.entry,e.live,
        e.c139,e.c112,e.c116,e.canonicalNext,over,PeerEvict.X86_64.zeroCompare,
        HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,
        slot,record,word,HeapFree.word,chunk,BitVec.add_assoc,Probe,Filled,link,gl,gt,ch,len,tl,e.input,ip,live,mem,sp,pt,ar,st,qu,c1,c2,addLink,test']
      exact regs
    obtain ⟨l,tr,ok,rest⟩ := all
    exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩
  · rw [if_neg test]
    let path : List (Fin 41) := [21, 22, 23, 24, 25, 26, 27, 28, 29]
    have test' : q.tail ≠ 18446744073709551615#64 := test
    have all : Located b t path ∧ trace t path = (chunkPhase b s q ++ fullPhase b) ∧
        (∀ o ∈ (chunkPhase b s q ++ fullPhase b), permits r o) ∧
        Probe s (roll t path) (b+116) ∧ Filled s (roll t path) q := by
      simp [path,chunkPhase,fullPhase,trace,Located,roll,effect,plus,store,load,shiftRight,branch,cmp,zero,
        ShellSize.X86_64.multiplied,permits,observationAt,instructions,sites,offsets,Kept,
        Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
        Cpu.undefBit,Value.writeView,ret,read,write,e.codeImage,e.entry,e.live,
        e.c139,e.c112,e.c116,e.canonicalNext,over,PeerEvict.X86_64.zeroCompare,
        HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,
        slot,record,word,HeapFree.word,chunk,BitVec.add_assoc,Probe,Filled,link,gl,gt,ch,len,tl,e.input,ip,live,mem,sp,pt,ar,st,qu,c1,c2,addLink,test']
      exact regs
    obtain ⟨l,tr,ok,rest⟩ := all
    exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.GSPush.X86_64
