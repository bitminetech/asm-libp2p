import Proofs.HeapAllocX86_64Memory
import Proofs.StreamOpenX86_64Ranges
namespace Libp2p.StreamOpen.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)



theorem stepSend (e : Boundary r b s q) (d : Live s t (b+168))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m)
    (nz : slot q ≠ 0) (h0 : t.regs.rdi = ptr s) (h3 : t.regs.rcx = ptr s+slot q) (h4 : t.regs.r8 = arg s) :
    ∃ v, Part r b s q sendPath t v ∧
      v.rip = (b-76256) ∧ v.ms = none ∧ v.regs.rsp = link s ∧ Kept s v ∧ v.mem = (write (write (write (write (write (write m (ptr s+slot q+352) (q.target)) (ptr s+slot q+48) (q.tag)) (ptr s+slot q+288) (q.list)) (ptr s+slot q+296) (q.count)) (frame s+72) (19)) (link s) (b+238)) ∧ v.regs.rdi = ptr s ∧ v.regs.rsi = (frame s+64) ∧ v.regs.rdx = (b-86456) := by
  have im := loaded e (allChanges st)
  have regs := d.regs
  unfold Kept at regs
  have callpc := e.cGreet
  have linkW := e.linkW
  have g1 := e.inputR 8 (by decide)
  have v1 := (headerRead e st 8 (by decide)).trans e.fields.target
  have g2 := (slotAccess e nz 352 (by decide)).2
  have st1 := wrote st (p:=ptr s+slot q+352) (v:=q.target) (fun _ h => .inr (.inr (.inl (slotWithin (s:=s) e.valid nz 352 (by decide) h))))
  have im2 := loaded e (allChanges st1)
  have g3 := e.inputR 16 (by decide)
  have v3 := (headerRead e st1 16 (by decide)).trans e.fields.tag
  have g4 := (slotAccess e nz 48 (by decide)).2
  have st2 := wrote st1 (p:=ptr s+slot q+48) (v:=q.tag) (fun _ h => .inr (.inr (.inl (slotWithin (s:=s) e.valid nz 48 (by decide) h))))
  have im4 := loaded e (allChanges st2)
  have g5 := e.inputR 24 (by decide)
  have v5 := (headerRead e st2 24 (by decide)).trans e.fields.proposals
  have g6 := (slotAccess e nz 288 (by decide)).2
  have st3 := wrote st2 (p:=ptr s+slot q+288) (v:=q.list) (fun _ h => .inr (.inr (.inl (slotWithin (s:=s) e.valid nz 288 (by decide) h))))
  have im6 := loaded e (allChanges st3)
  have g7 := e.inputR 32 (by decide)
  have v7 := (headerRead e st3 32 (by decide)).trans e.fields.count
  have g8 := (slotAccess e nz 296 (by decide)).2
  have st4 := wrote st3 (p:=ptr s+slot q+296) (v:=q.count) (fun _ h => .inr (.inr (.inl (slotWithin (s:=s) e.valid nz 296 (by decide) h))))
  have im8 := loaded e (allChanges st4)
  have g9 := (e.stack 72 (by decide)).2
  have st5 := wrote st4 (p:=frame s+72) (v:=19) (fun _ h => .inl (by have key : frame s+72 = frame s+64+word 8 := (by unfold word; bv_omega); rw [key] at h; exact sub 8 (by decide) h))
  have im9 := loaded e (allChanges st5)
  simp [word,read,write,ptr,arg,out,BitVec.add_assoc,link,BitVec.sub_eq_add_neg] at g1 v1 g2 im2 g3 v3 g4 im4 g5 v5 g6 im6 g7 v7 g8 im8 g9 im9 callpc linkW im h0 h3 h4
  let v := roll t sendPath
  have test : Located b t sendPath ∧ trace t sendPath = sendPath.map (event b s q) ∧
      (∀ o ∈ sendPath.map (event b s q), permits r o) ∧
      v.rip = (b-76256) ∧ v.ms = none ∧ v.regs.rsp = link s ∧ Kept s v ∧ v.mem = (write (write (write (write (write (write m (ptr s+slot q+352) (q.target)) (ptr s+slot q+48) (q.tag)) (ptr s+slot q+288) (q.list)) (ptr s+slot q+296) (q.count)) (frame s+72) (19)) (link s) (b+238)) ∧ v.regs.rdi = ptr s ∧ v.regs.rsi = (frame s+64) ∧ v.regs.rdx = (b-86456) := by
    simp [v,sendPath,d.pc,d.running,d.sp,mem,g1,v1,g2,im2,g3,v3,g4,im4,g5,v5,g6,im6,g7,v7,g8,im8,g9,im9,callpc,linkW,im,h0,h3,h4,live_iff,regs,BitVec.sub_eq_add_neg,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.neFlag]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨v,?_,rest⟩
  unfold Part
  rw [← tr]
  exact loc.run e.code (tr.symm ▸ ok)

end Libp2p.StreamOpen.X86_64
