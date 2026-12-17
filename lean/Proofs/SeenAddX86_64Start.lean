import Proofs.SeenAddReference
import Proofs.HeapAllocX86_64Memory
import Proofs.SeenAddX86_64Memory
namespace Libp2p.SeenAdd.X86_64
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
    ∃ u, Part r b s q startPath s u ∧ Live s u (if full q then b+34 else b+63) ∧ u.mem = ins s ∧ ptr u = ptr s ∧ arg u = arg s := by
  have i1 := localImage e (low s)
  have i2 := localImage e (two s)
  have w0 := (e.stack 0 (by decide)).2
  have w1 := (e.stack 8 (by decide)).2
  have i3 := localImage e (insAll s)
  have used : read (ins s) (ptr s+1536) = word q.used := by
    refine Eq.trans ((insAll s).read ?_) e.fields.used
    exact fun _ g h => e.stackApart _ (.inl h) (sub 1536 (by have := e.valid.header; omega) g)
  have rused := (e.stateRights 1536 (by have := e.valid.header; omega)).1
  have capacity : read (ins s) (ptr s+1376) = word q.capacity := by
    refine Eq.trans ((insAll s).read ?_) e.fields.capacity
    exact fun _ g h => e.stackApart _ (.inl h) (sub 1376 (by have := e.valid.header; omega) g)
  have rcapacity := (e.stateRights 1376 (by have := e.valid.header; omega)).1
  have w2 := (e.stack 16 (by decide)).2
  simp [frame,word,read,write,ptr,arg,out,saved,ins,BitVec.add_assoc] at i1 i2 i3 w0 w1 w2 used capacity rused rcapacity
  have branch : q.used % 18446744073709551616 < q.capacity % 18446744073709551616 ↔ ¬ full q :=
    Nat.not_le.symm.trans (not_congr e.valid.fullTest)
  let v := roll s startPath
  have test : Located b s startPath ∧ trace s startPath = startPath.map (event b s q) ∧
      (∀ o ∈ startPath.map (event b s q), permits r o) ∧
      Live s v (if full q then b+34 else b+63) ∧ v.mem = ins s ∧ ptr v = ptr s ∧ arg v = arg s := by
    simp [v,frame,startPath,saved,ins,live_iff,i1,i2,i3,w0,w1,w2,used,capacity,rused,rcapacity,below,BitVec.lt_def,e.cSkip,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
    all_goals by_cases h : full q <;> simp [branch,h,e.cSkip,show canonical (b+63#64) = true from e.cSkip,Kept]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨v,?_,rest⟩
  unfold Part
  rw [← tr]
  exact loc.run e.code (tr.symm ▸ ok)

end Libp2p.SeenAdd.X86_64
