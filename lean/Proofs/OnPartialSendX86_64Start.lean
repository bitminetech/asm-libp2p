import Proofs.HeapAllocX86_64Memory
import Proofs.OnPartialSendX86_64Memory
namespace Libp2p.OnPartialSend.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


theorem live_iff {pc : Word} : Live s t pc ↔
    t.rip = pc ∧ t.ms = none ∧ t.regs.rsp = frame s ∧ Kept s t :=
  ⟨fun h => ⟨h.pc,h.running,h.sp,h.regs⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩


theorem start (e : Boundary r b s q) :
    ∃ u, Part r b s q startPath s u ∧ Live s u (if q.enabled = 0 then b+264 else b+32) ∧
      u.mem = staged s ∧ ptr u = ptr s ∧ arg u = arg s := by
  have en := (readFixed e 1216 (by have := e.valid.key.header; omega) (stagedAll s)).trans e.fields.enabled
  have i1 := localImage e (low s)
  have i2 := localImage e (savedAll s)
  have i3 := localImage e (stagedAll s)
  have w0 := (e.stack 0 (by decide)).2
  have w1 := (e.stack 8 (by decide)).2
  have w2 := (e.stack 16 (by decide)).2
  have er := e.enableR
  have ca : canonical (b+264#64) = true := e.cQuit
  simp [frame,word,read,write,ptr,arg,out,staged,saved,BitVec.add_assoc] at i1 i2 i3 w0 w1 w2 en er
  let v := roll s startPath
  have test : Located b s startPath ∧ trace s startPath = startPath.map (event b s q) ∧
      (∀ o ∈ startPath.map (event b s q), permits r o) ∧
      Live s v (if q.enabled = 0 then b+264 else b+32) ∧ v.mem = staged s ∧ ptr v = ptr s ∧ arg v = arg s := by
    by_cases hz : q.enabled = 0#64 <;>
      simp [v,frame,startPath,live_iff,staged,saved,i1,i2,i3,w0,w1,w2,er,en,ca,hz,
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

end Libp2p.OnPartialSend.X86_64
