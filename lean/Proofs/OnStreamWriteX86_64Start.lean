import Proofs.OnStreamWriteX86_64Lookup
namespace Libp2p.OnStreamWrite.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
attribute [local instance] AppStream.X86_64.fixedPlacement AppStream.X86_64.fixedStream
open StreamQueue.X86_64 (weaken self)

theorem start (e : Boundary r b s q) : Part r b s q startPath s (probe b s) := by
  have i1 := localImage e (low s)
  have i2 := localImage e (two s)
  have i3 := localImage e (savedAll s)
  have w0 := (e.stack 0 (by decide)).2
  have w1 := (e.stack 8 (by decide)).2
  have w2 := (e.stack 16 (by decide)).2
  have w3 := e.linkW
  simp [slot,saved,pair,ptr,arg,actions,write,frame,word] at i1 i2 i3 w0 w1 w2 w3
  have test : Located b s startPath ∧
      trace s startPath = startPath.map (event b s q) ∧
      (∀ o ∈ startPath.map (event b s q), permits r o) ∧
      roll s startPath = probe b s := by
    simp [startPath,probe,child,pair,saved,frame,slot,ptr,arg,actions,i1,i2,i3,w0,w1,w2,w3,e.c208,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
    exact e.c208
  obtain ⟨loc,tr,ok,eq⟩ := test
  unfold Part
  rw [← tr,← eq]
  exact loc.run e.code (tr.symm ▸ ok)

structure Live (s t : Cpu) (atPC : Word) : Prop where
  pc : t.rip = atPC
  running : t.ms = none
  sp : t.regs.rsp = frame s
  regs : Kept s t

theorem lookup (e : Boundary r b s q) :
    ∃ x, AppStream.X86_64.Run (b+208) (probe b s) q.row.streams x ∧
      Live s x (b+32) ∧ x.mem = checked b s q := by
  obtain ⟨x,k⟩ := AppStream.X86_64.serial e.lookupEntry
  refine ⟨x,k.run,⟨k.pc.trans (stored (saved s) (slot s) (b+32)),k.ms,?_,?_⟩,k.mem⟩
  · exact k.stack.trans (BitVec.sub_add_cancel _ _)
  · have g := k.saved
    simp only [AppStream.X86_64.kept,VarintLength.X86_64.ambient,Prod.mk.injEq] at g
    obtain ⟨a,b,_,c,d,e,f,_,h⟩ := g
    exact ⟨a,b,c,d,e,f,h⟩

end Libp2p.OnStreamWrite.X86_64
