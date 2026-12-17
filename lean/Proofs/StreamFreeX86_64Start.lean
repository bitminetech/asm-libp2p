import Proofs.HeapAllocX86_64Memory
import Proofs.StreamFreeX86_64Memory
namespace Libp2p.StreamFree.X86_64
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

theorem below (f : Flags) (a b : Val) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a < b) := by
  have h := OnStreamClose.X86_64.aeFlag f a b
  simp [Cc.eval,BitVec.lt_def] at h ⊢
  exact h

theorem start (e : Boundary r b s q) :
    ∃ u, Part r b s q startPath s u ∧ u.rip = b-73904 ∧ u.ms = none ∧ u.regs.rsp = link s ∧ Kept s u ∧ u.mem = write (saved s) (link s) (b+18) ∧ ptr u = ptr s ∧ arg u = arg s := by
  have i1 := localImage e (low s)
  have i2 := localImage e (two s)
  have w0 := (e.stack 0 (by decide)).2
  have w1 := (e.stack 8 (by decide)).2
  have ca : canonical (b+18446744073709477712#64) = true := by rw [show b+18446744073709477712#64 = b-73904 by bv_omega]; exact e.cReset
  have lw := e.linkW
  simp [frame,word,read,write,ptr,arg,saved,BitVec.add_assoc,link] at i1 i2 w0 w1 lw
  let v := roll s startPath
  have test : Located b s startPath ∧ trace s startPath = startPath.map (event b s q) ∧
      (∀ o ∈ startPath.map (event b s q), permits r o) ∧
      v.rip = b-73904 ∧ v.ms = none ∧ v.regs.rsp = link s ∧ Kept s v ∧
      v.mem = write (saved s) (link s) (b+18) ∧ ptr v = ptr s ∧ arg v = arg s := by
    simp [v,frame,startPath,saved,i1,i2,w0,w1,lw,ca,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      show Value.trunc .d 0#64 = 0#64 by decide,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,link,word]
    all_goals try bv_omega
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨v,?_,rest⟩
  unfold Part
  rw [← tr]
  exact loc.run e.code (tr.symm ▸ ok)

end Libp2p.StreamFree.X86_64
