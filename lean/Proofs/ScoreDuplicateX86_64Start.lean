import Proofs.HeapAllocX86_64Memory
import Proofs.ScoreDuplicateX86_64Memory
namespace Libp2p.ScoreDuplicate.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)



theorem live_iff {pc : Word} : Live s t pc ↔
    t.rip = pc ∧ t.ms = none ∧ t.regs.rsp = frame s ∧ Kept s t :=
  ⟨fun h => ⟨h.pc,h.running,h.sp,h.regs⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

theorem start (e : Boundary r b s q) :
    ∃ u, Part r b s q beginPath s u ∧ Live s u (b+20) ∧
      u.mem = saved s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rcx = seenAddr (ptr s) q := by
  have i1 := localImage e (low s)
  have i2 := localImage e (savedAll s)
  have w0 := (e.stack 0 (by decide)).2
  have w1 := (e.stack 8 (by decide)).2
  have hv := (readArg e 24 (by decide)).trans e.fields.offset
  have hr := e.offsetR
  simp [frame,word,read,write,ptr,arg,saved,seenAddr,BitVec.add_assoc] at i1 i2 w0 w1 hr hv
  let v := roll s beginPath
  have test : Located b s beginPath ∧ trace s beginPath = beginPath.map (event b s q) ∧
      (∀ o ∈ beginPath.map (event b s q), permits r o) ∧
      Live s v (b+20) ∧ v.mem = saved s ∧ ptr v = ptr s ∧ arg v = arg s ∧ v.regs.rcx = seenAddr (ptr s) q := by
    simp [v,frame,beginPath,live_iff,saved,seenAddr,HeapAlloc.X86_64.geFlag,i1,i2,w0,w1,hr,hv,BitVec.add_comm (BitVec.ofNat 64 q.seen) s.regs.rdi,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨v,?_,rest⟩
  unfold Part
  rw [← tr]
  exact loc.run e.code (tr.symm ▸ ok)

end Libp2p.ScoreDuplicate.X86_64
