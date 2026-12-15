import Proofs.QuicConfigARM64Ready
namespace Libp2p.QuicConfig.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem group19 (e : CallBoundary b s q) (r : Ready b s t q 164 19) :
    ∃ u, Segment b t [(b+164,[.write ((arg s)+152) 8])] u ∧ Ready b s u q 168 20 := by
  let xs : List (Fin 48) := [41]
  have m := r.mem
  have st := r.pcEq
  have f := r.regs 0#5 (by decide)
  have g := r.regs 1#5 (by decide)
  have image19 := loaded e (stable s q 19 (by decide))
  have out19 : (stage s q 19).canWrite ((arg s)+word 152) 8 = true := by rw [(stable s q 19 (by decide)).2.2.1]; exact e.write 19 (by decide)
  have put19 : Memory.write64 (stage s q 19) ((arg s)+word 152) (field q 19) = stage s q 20 := rfl
  have image20 := loaded e (stable s q 20 (by decide))
  simp [field,word,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at st image19 out19 put19 image20
  have loc : Located b t xs ∧ trace b t xs = [(b+164,[.write ((arg s)+152) 8])] ∧
      (roll b t xs).pc = b+word 168 ∧ (roll b t xs).mem = stage s q 20 := by
    simp [xs,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      RegFile.read,RegFile.write,Reg.xzr,allowed,half,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      st,r.running,e.code,word,m,f,g,
      image19,out19,put19,image20]
  obtain ⟨ok,traceEq,pc,mem⟩ := loc
  have run := ok.run
  rw [traceEq] at run
  refine ⟨_,run,pc,r.running,mem,r.ctx,?_⟩
  intro i h
  simp [xs,roll,scalar,State.setPC,State.setMem,State.writeReg64,RegFile.write,h,r.regs i h]

end Libp2p.QuicConfig.ARM64
