import Proofs.HeapAllocX86_64Memory
import Proofs.OnPartialScoreX86_64Memory
namespace Libp2p.OnPartialScore.X86_64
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
    ∃ u, Part r b s q startPath s u ∧ Live s u (if q.peers.count ≤ index q then b+153 else b+40) ∧
      u.mem = saved s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rcx = q.handle ∧ u.regs.rdx = peer q := by
  have cn : (word q.peers.count).toNat = q.peers.count :=
    Nat.mod_eq_of_lt (by have := e.valid.peers.countLimit; omega)
  have pi := peerNat q
  have ct := (readFixed e 1336 (by have := e.valid.key.header; omega) (savedAll s)).trans e.fields.count
  have i1 := localImage e (low s)
  have i2 := localImage e (savedAll s)
  have w0 := (e.stack 0 (by decide)).2
  have w1 := (e.stack 8 (by decide)).2
  have hr := e.handleR
  have cr := e.countR
  have hv : read (saved s) (arg s+272) = q.handle := by
    refine Eq.trans ((savedAll s).read ?_) e.fields.handle
    exact fun _ a g => (e.separate _ (.inl (.inl g))).2.1 (sub 272 (by decide) a)
  have ca : canonical (b+153#64) = true := e.cQuit
  simp [frame,word,read,write,ptr,arg,saved,peer,BitVec.add_assoc] at i1 i2 w0 w1 ct hr cr hv pi cn
  let v := roll s startPath
  have test : Located b s startPath ∧ trace s startPath = startPath.map (event b s q) ∧
      (∀ o ∈ startPath.map (event b s q), permits r o) ∧
      Live s v (if q.peers.count ≤ index q then b+153 else b+40) ∧ v.mem = saved s ∧ ptr v = ptr s ∧ arg v = arg s ∧ v.regs.rcx = q.handle ∧ v.regs.rdx = peer q := by
    by_cases hz : q.peers.count ≤ index q <;>
      simp [v,frame,startPath,live_iff,saved,peer,HeapAlloc.X86_64.geFlag,i1,i2,w0,w1,ct,hr,cr,hv,pi,Nat.mod_eq_of_lt cn,ca,hz,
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

end Libp2p.OnPartialScore.X86_64
