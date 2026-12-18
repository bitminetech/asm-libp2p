import Proofs.CandidatesX86_64Flow
import Proofs.GSIDontWantX86_64Start
namespace Libp2p.GSIDontWant.X86_64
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


variable {cur cell count : Word} {x : Entry} {n : Nat}
theorem thresholdCheck (e : Boundary r b s q) (d : Live s t (b+29)) (mem : t.mem = saved s) (p : ptr t = ptr s) (src : arg t = arg s) (th : t.regs.rax = q.threshold) :
    ∃ u, Part r b s 0 0 (thresholdPath) t u ∧ Live s u (if q.threshold ≤ q.length then b+38 else b+214) ∧ u.mem = saved s ∧ ptr u = ptr s ∧ arg u = arg s := by
  have regs := d.regs
  unfold Kept at regs
  have im := localImage e (savedAll s)
  have val : read (saved s) (arg s+word 0) = q.length := (headerRead (m:=saved s) e (self _ _) 0 (by decide)).trans (by simpa [word] using e.fields.2.1)
  have gr := e.lengthR
  have ca := e.cQuit

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im val p src th gr ca
  let path := thresholdPath
  have test : Located b t path ∧
      trace t path = path.map (event b s 0 0) ∧
      (∀ o ∈ path.map (event b s 0 0), permits r o) ∧
      Live s (roll t path) (if q.threshold ≤ q.length then b+38 else b+214) ∧ (roll t path).mem = saved s ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s := by
    by_cases hz : q.threshold ≤ q.length <;> simp [path,thresholdPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,val,p,src,th,gr,ca,Candidates.X86_64.below,show q.length.toNat < q.threshold.toNat ↔ ¬q.threshold ≤ q.length by bv_omega,show q.threshold.toNat ≤ q.length.toNat ↔ q.threshold ≤ q.length by rfl,hz,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.neFlag]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (thresholdPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem loadScan (e : Boundary r b s q) (d : Live s t (b+38)) (mem : t.mem = saved s) (p : ptr t = ptr s) (src : arg t = arg s) :
    ∃ u, Part r b s 0 0 (beginScanPath) t u ∧ Live s u (b+56) ∧ u.mem = saved s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rdx = word q.rows.length ∧ u.regs.rcx = q.start ∧ u.regs.r8 = q.first := by
  have regs := d.regs
  unfold Kept at regs
  have im := localImage e (savedAll s)
  have start := (readFixed e 1328 (by have := e.valid.extent; omega) (savedAll s)).trans e.fields.2.2.1
  have count := (readFixed e 1336 (by have := e.valid.extent; omega) (savedAll s)).trans e.fields.2.2.2.1
  have first := (headerRead (m:=saved s) e (self _ _) 16 (by decide)).trans e.fields.2.2.2.2.1
  have startR := e.startR
  have countR := e.countR
  have firstR := e.firstR

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at p src im start count first startR countR firstR
  let path := beginScanPath
  have test : Located b t path ∧
      trace t path = path.map (event b s 0 0) ∧
      (∀ o ∈ path.map (event b s 0 0), permits r o) ∧
      Live s (roll t path) (b+56) ∧ (roll t path).mem = saved s ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s ∧ (roll t path).regs.rdx = word q.rows.length ∧ (roll t path).regs.rcx = q.start ∧ (roll t path).regs.r8 = q.first := by
    simp [path,beginScanPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      p,src,im,start,count,first,startR,countR,firstR,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.neFlag]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (beginScanPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.GSIDontWant.X86_64
