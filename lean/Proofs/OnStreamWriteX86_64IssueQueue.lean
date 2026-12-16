import Proofs.OnStreamWriteX86_64Select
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

theorem issueQueue (e : Boundary r b s q) (d : Live s t (b+93))
    (mem : t.mem = marked b s q) (k : Active q) (y : SelectArgs s t q) :
    ∃ u, Part r b s q queuePath t u ∧ ChildArgs s u (prepared s q (marked b s q)) (b+69664) (b+121) (frame s+24) (arg s+32) ∧
    Kept s u := by
  have regs := d.regs
  unfold Kept at regs
  have link := e.linkW
  simp [slot] at link
  have h := restStack (markedStable e) q
  have h1 := wrote h (p:=frame s+24) (v:=0) (fun _ a => .inr (.inl (innerWord s 0 (by decide) a)))
  have h2 := wrote h1 (p:=frame s+32) (v:=count q) (fun _ a => .inr (.inl (innerWord s 8 (by decide) a)))
  have im := loaded e (allChanges h)
  have im1 := loaded e (allChanges h1)
  have im2 := loaded e (allChanges h2)
  have w24 := (e.stack 24 (by decide)).2
  have w32 := (e.stack 32 (by decide)).2
  have call : canonical (b+69664#64) = true := e.c69664
  obtain ⟨x,y,z⟩ := y k
  simp [ptr,arg,write,word] at x y im1 im2 w24 w32
  have test : Located b t queuePath ∧
      trace t queuePath = queuePath.map (event b s q) ∧
      (∀ o ∈ queuePath.map (event b s q), permits r o) ∧
      ChildArgs s (roll t queuePath) (prepared s q (marked b s q)) (b+69664) (b+121) (frame s+24) (arg s+32) ∧ Kept s (roll t queuePath) := by
    simp [queuePath,ChildArgs,prepared,d.pc,d.running,d.sp,regs,mem,ptr,arg,actions,slot,im,link,call,im1,im2,w24,w32,x,y,z,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t queuePath,?_,rest⟩
  unfold Part
  rw [← tr]
  exact loc.run e.code (tr.symm ▸ ok)

end Libp2p.OnStreamWrite.X86_64
