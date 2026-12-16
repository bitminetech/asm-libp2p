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

theorem issueAbort (e : Boundary r b s q) (d : Live s t (b+126))
    (mem : t.mem = beforeAbort b s q) (h : Stable (Rest s q) (saved s) (beforeAbort b s q)) :
    ∃ u, Part r b s q abortPath t u ∧ ChildArgs s u (write (beforeAbort b s q) (frame s+56) 4) (b-2096) (b+154) (frame s+40) (actions s) ∧
    Kept s u := by
  have regs := d.regs
  unfold Kept at regs
  have link := e.linkW
  simp [slot,BitVec.sub_eq_add_neg] at link
  have h1 := wrote h (p:=frame s+56) (v:=4) (fun _ a => .inr (.inl (innerWord s 32 (by decide) a)))
  have x := keep0 e h1
  have y := keep16 e h1
  have im := loaded e (allChanges h)
  have im1 := loaded e (allChanges h1)
  have r0 := (e.stack 0 (by decide)).1
  have r16 := (e.stack 16 (by decide)).1
  have w56 := (e.stack 56 (by decide)).2
  have call : canonical (b+18446744073709549520#64) = true := by
    simpa [BitVec.sub_eq_add_neg] using e.cAbort
  simp [ptr,actions,read,write,word] at x y im1 r0 r16 w56
  have test : Located b t abortPath ∧
      trace t abortPath = abortPath.map (event b s q) ∧
      (∀ o ∈ abortPath.map (event b s q), permits r o) ∧
      ChildArgs s (roll t abortPath) (write (beforeAbort b s q) (frame s+56) 4) (b-2096) (b+154) (frame s+40) (actions s) ∧ Kept s (roll t abortPath) := by
    simp [abortPath,ChildArgs,prepared,d.pc,d.running,d.sp,regs,mem,ptr,arg,actions,slot,im,link,call,im1,r0,r16,w56,x,y,BitVec.sub_eq_add_neg,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t abortPath,?_,rest⟩
  unfold Part
  rw [← tr]
  exact loc.run e.code (tr.symm ▸ ok)

end Libp2p.OnStreamWrite.X86_64
