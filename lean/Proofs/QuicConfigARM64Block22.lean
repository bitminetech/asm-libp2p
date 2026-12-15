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

theorem group22 (e : CallBoundary b s q) (r : Ready b s t q 176 22) :
    ∃ u, Segment b t [(b+176,[.write ((arg s)+176) 8])] u ∧ Ready b s u q 180 23 := by
  let xs : List (Fin 48) := [44]
  have m := r.mem
  have st := r.pcEq
  have f := r.regs 0#5 (by decide)
  have g := r.regs 1#5 (by decide)
  have image22 := loaded e (stable s q 22 (by decide))
  have out22 : (stage s q 22).canWrite ((arg s)+word 176) 8 = true := by rw [(stable s q 22 (by decide)).2.2.1]; exact e.write 22 (by decide)
  have put22 : Memory.write64 (stage s q 22) ((arg s)+word 176) (field q 22) = stage s q 23 := rfl
  have image23 := loaded e (stable s q 23 (by decide))
  simp [field,word,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at st image22 out22 put22 image23
  have loc : Located b t xs ∧ trace b t xs = [(b+176,[.write ((arg s)+176) 8])] ∧
      (roll b t xs).pc = b+word 180 ∧ (roll b t xs).mem = stage s q 23 := by
    simp [xs,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      RegFile.read,RegFile.write,Reg.xzr,allowed,half,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      st,r.running,e.code,word,m,f,g,
      image22,out22,put22,image23]
  obtain ⟨ok,traceEq,pc,mem⟩ := loc
  have run := ok.run
  rw [traceEq] at run
  refine ⟨_,run,pc,r.running,mem,r.ctx,?_⟩
  intro i h
  simp [xs,roll,scalar,State.setPC,State.setMem,State.writeReg64,RegFile.write,h,r.regs i h]

end Libp2p.QuicConfig.ARM64
