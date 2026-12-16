import Proofs.ConnNewX86_64Select
namespace Libp2p.ConnNew.X86_64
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
open StreamQueue.X86_64 (weaken self)

theorem issue (e : Boundary r b s q) (d : Live s t (b+99)) (mem : t.mem = checked b s q)
    (args : Args s t q) :
    ∃ u, Part r b s q (heapPath) t u ∧ Kept s u ∧ HeapArgs b s u q := by
  have regs := d.regs
  unfold Kept at regs
  have st := slotRest e.valid b s
  have im := loaded e (allChanges st)
  have h := wrote st (p:=frame s+48) (v:=65552) (fun _ a => .inr (.inl (innerWord s 24 (by decide) a)))
  have im1 := loaded e (allChanges h)
  have w := (e.stack 48 (by decide)).2
  have gw := e.linkW
  have ca := e.cHeap
  simp [BitVec.sub_eq_add_neg] at ca
  have x := args.1
  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im im1 x w gw
  let path := heapPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Kept s (roll t path) ∧ HeapArgs b s (roll t path) q := by
    simp [path,heapPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      show q.flags &&& 1024#64 = quic q from rfl,im,im1,x,w,gw,HeapArgs,ca,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
    all_goals try simp [BitVec.sub_eq_add_neg,ca]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (heapPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.ConnNew.X86_64
