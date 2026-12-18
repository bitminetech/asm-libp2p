import Proofs.HeapAllocX86_64Memory
import Proofs.OnOpenStreamX86_64Ranges
namespace Libp2p.OnOpenStream.X86_64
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

theorem stepPrepare (e : Boundary r b s q) (d : Live s t (b+120))
    (mem : t.mem = m) (st : Stable (Rest s q) (spilled s) m)
     (h0 : t.regs.rdi = ptr s) :
    ∃ v, Part r b s q preparePath t v ∧
      v.rip = (b+624) ∧ v.ms = none ∧ v.regs.rsp = link s ∧ Kept s v ∧ v.mem = (write ((write (write (write m (frame s+56) (4)) (frame s+80) (word q.count)) (frame s+96) (word (bytes q)))) (link s) (b+177)) ∧ v.regs.rdi = ptr s ∧ v.regs.rsi = frame s+96 ∧ v.regs.rdx = frame s+72 := by
  have im := loaded e (allChanges st)
  have regs := d.regs
  unfold Kept at regs
  have callpc := e.cAllocate
  have linkW := e.linkW
  have grant40 := (e.stack 56 (by decide)).2
  have st1 := packet st (4) 0 (by decide)
  have im1 := loaded e (allChanges st1)
  have grant24 := (e.stack 40 (by decide)).1
  have read24 := keep40 e st1
  have eventR := (e.inputR 32 (by omega))
  have eventVal := (headerRead e st1 32 (by omega)).trans e.fields.count
  have grant64 := (e.stack 80 (by decide)).2
  have st2 := packet st1 (word q.count) 24 (by decide)
  have im2 := loaded e (allChanges st2)
  have grant80 := (e.stack 96 (by decide)).2
  have st3 := packet st2 (word (bytes q)) 40 (by decide)
  have im3 := loaded e (allChanges st3)
  simp [bytes,BitVec.ofNat_mul,word,read,write,ptr,arg,out,BitVec.add_assoc,link,BitVec.sub_eq_add_neg] at grant40 im1 grant24 read24 eventR eventVal grant64 im2 grant80 im3 callpc linkW im h0
  let v := roll t preparePath
  have test : Located b t preparePath ∧ trace t preparePath = preparePath.map (event b s q) ∧
      (∀ o ∈ preparePath.map (event b s q), permits r o) ∧
      v.rip = (b+624) ∧ v.ms = none ∧ v.regs.rsp = link s ∧ Kept s v ∧ v.mem = (write ((write (write (write m (frame s+56) (4)) (frame s+80) (word q.count)) (frame s+96) (word (bytes q)))) (link s) (b+177)) ∧ v.regs.rdi = ptr s ∧ v.regs.rsi = frame s+96 ∧ v.regs.rdx = frame s+72 := by
    simp [v,preparePath,d.pc,d.running,d.sp,mem,grant40,im1,grant24,read24,eventR,eventVal,grant64,im2,grant80,im3,callpc,linkW,im,h0,live_iff,regs,BitVec.sub_eq_add_neg,bytes,BitVec.ofNat_mul,ShellSize.X86_64.imul_low,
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

end Libp2p.OnOpenStream.X86_64
