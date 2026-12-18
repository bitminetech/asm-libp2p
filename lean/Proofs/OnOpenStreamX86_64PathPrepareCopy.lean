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

theorem stepPrepareCopy (e : Boundary r b s q) (d : Live s t (b+191))
    (mem : t.mem = m) (st : Stable (Rest s q) (spilled s) m)
    (size : read m (frame s+96) = word (bytes q)) (h2 : t.regs.rdx = allocation q) :
    ∃ v, Part r b s q prepareCopyPath t v ∧
      v.rip = (b-102176) ∧ v.ms = none ∧ v.regs.rsp = link s ∧ Kept s v ∧ v.mem = (write ((write (write (write (write (write m (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0)) (frame s+112) (0)) (frame s+120) (0))) (link s) (b+258)) ∧ v.regs.rdi = frame s+88 ∧ v.regs.rsi = arg s+40 ∧ v.regs.rdx = ptr s+allocation q := by
  have im := loaded e (allChanges st)
  have regs := d.regs
  unfold Kept at regs
  have callpc := e.cCopy
  have linkW := e.linkW
  have grant16 := (e.stack 32 (by decide)).1
  have read16 := keep32 e st
  have grant24 := (e.stack 40 (by decide)).1
  have read24 := keep40 e st
  have grant80 := (e.stack 96 (by decide)).1
  have grant88 := (e.stack 104 (by decide)).2
  have st1 := packet st (word (bytes q)) 48 (by decide)
  have im1 := loaded e (allChanges st1)
  have grant112 := (e.stack 128 (by decide)).2
  have st2 := packet st1 (word (bytes q)) 72 (by decide)
  have im2 := loaded e (allChanges st2)
  have grant72 := (e.stack 88 (by decide)).2
  have st3 := packet st2 (0) 32 (by decide)
  have im3 := loaded e (allChanges st3)
  have grant96 := (e.stack 112 (by decide)).2
  have st4 := packet st3 (0) 56 (by decide)
  have im4 := loaded e (allChanges st4)
  have grant104 := (e.stack 120 (by decide)).2
  have st5 := packet st4 (0) 64 (by decide)
  have im5 := loaded e (allChanges st5)
  have swap := BitVec.add_comm (allocation q) (ptr s)
  simp [word,read,write,ptr,arg,out,BitVec.add_assoc,link,BitVec.sub_eq_add_neg] at grant16 read16 grant24 read24 grant80 size grant88 im1 grant112 im2 grant72 im3 grant96 im4 grant104 im5 swap callpc linkW im h2
  let v := roll t prepareCopyPath
  have test : Located b t prepareCopyPath ∧ trace t prepareCopyPath = prepareCopyPath.map (event b s q) ∧
      (∀ o ∈ prepareCopyPath.map (event b s q), permits r o) ∧
      v.rip = (b-102176) ∧ v.ms = none ∧ v.regs.rsp = link s ∧ Kept s v ∧ v.mem = (write ((write (write (write (write (write m (frame s+104) (word (bytes q))) (frame s+128) (word (bytes q))) (frame s+88) (0)) (frame s+112) (0)) (frame s+120) (0))) (link s) (b+258)) ∧ v.regs.rdi = frame s+88 ∧ v.regs.rsi = arg s+40 ∧ v.regs.rdx = ptr s+allocation q := by
    simp [v,prepareCopyPath,d.pc,d.running,d.sp,mem,grant16,read16,grant24,read24,grant80,size,grant88,im1,grant112,im2,grant72,im3,grant96,im4,grant104,im5,swap,callpc,linkW,im,h2,live_iff,regs,BitVec.sub_eq_add_neg,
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
