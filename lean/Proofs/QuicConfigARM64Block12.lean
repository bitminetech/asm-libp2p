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

theorem group12 (e : CallBoundary b s q) (r : Ready b s t q 96 12) :
    ∃ u, Segment b t [(b+96,[.read ((ptr s)+728) 8]),
    (b+100,[.write ((arg s)+96) 8]),
    (b+104,[.read ((ptr s)+736) 8]),
    (b+108,[.write ((arg s)+104) 8]),
    (b+112,[.read ((ptr s)+744) 8]),
    (b+116,[.write ((arg s)+112) 8]),
    (b+120,[.read ((ptr s)+752) 8]),
    (b+124,[.write ((arg s)+120) 8])] u ∧ Ready b s u q 128 16 := by
  let xs : List (Fin 48) := [24, 25, 26, 27, 28, 29, 30, 31]
  have m := r.mem
  have st := r.pcEq
  have f := r.regs 0#5 (by decide)
  have g := r.regs 1#5 (by decide)
  have image12 := loaded e (stable s q 12 (by decide))
  have input12 := stageInput e 12 (by decide) 728 (by decide) (by decide)
  have grant12 := (stable s q 12 (by decide)).2.1 _ _ (e.read 728 (by decide) (by decide))
  have out12 : (stage s q 12).canWrite ((arg s)+word 96) 8 = true := by rw [(stable s q 12 (by decide)).2.2.1]; exact e.write 12 (by decide)
  have put12 : Memory.write64 (stage s q 12) ((arg s)+word 96) (field q 12) = stage s q 13 := rfl
  have image13 := loaded e (stable s q 13 (by decide))
  have input13 := stageInput e 13 (by decide) 736 (by decide) (by decide)
  have grant13 := (stable s q 13 (by decide)).2.1 _ _ (e.read 736 (by decide) (by decide))
  have out13 : (stage s q 13).canWrite ((arg s)+word 104) 8 = true := by rw [(stable s q 13 (by decide)).2.2.1]; exact e.write 13 (by decide)
  have put13 : Memory.write64 (stage s q 13) ((arg s)+word 104) (field q 13) = stage s q 14 := rfl
  have image14 := loaded e (stable s q 14 (by decide))
  have input14 := stageInput e 14 (by decide) 744 (by decide) (by decide)
  have grant14 := (stable s q 14 (by decide)).2.1 _ _ (e.read 744 (by decide) (by decide))
  have out14 : (stage s q 14).canWrite ((arg s)+word 112) 8 = true := by rw [(stable s q 14 (by decide)).2.2.1]; exact e.write 14 (by decide)
  have put14 : Memory.write64 (stage s q 14) ((arg s)+word 112) (field q 14) = stage s q 15 := rfl
  have image15 := loaded e (stable s q 15 (by decide))
  have input15 := stageInput e 15 (by decide) 752 (by decide) (by decide)
  have grant15 := (stable s q 15 (by decide)).2.1 _ _ (e.read 752 (by decide) (by decide))
  have out15 : (stage s q 15).canWrite ((arg s)+word 120) 8 = true := by rw [(stable s q 15 (by decide)).2.2.1]; exact e.write 15 (by decide)
  have put15 : Memory.write64 (stage s q 15) ((arg s)+word 120) (field q 15) = stage s q 16 := rfl
  have image16 := loaded e (stable s q 16 (by decide))
  simp [field,word,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at st image12 input12 grant12 out12 put12 image13 input13 grant13 out13 put13 image14 input14 grant14 out14 put14 image15 input15 grant15 out15 put15 image16
  have loc : Located b t xs ∧ trace b t xs = [(b+96,[.read ((ptr s)+728) 8]),
    (b+100,[.write ((arg s)+96) 8]),
    (b+104,[.read ((ptr s)+736) 8]),
    (b+108,[.write ((arg s)+104) 8]),
    (b+112,[.read ((ptr s)+744) 8]),
    (b+116,[.write ((arg s)+112) 8]),
    (b+120,[.read ((ptr s)+752) 8]),
    (b+124,[.write ((arg s)+120) 8])] ∧
      (roll b t xs).pc = b+word 128 ∧ (roll b t xs).mem = stage s q 16 := by
    simp [xs,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      RegFile.read,RegFile.write,Reg.xzr,allowed,half,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      st,r.running,e.code,word,m,f,g,
      image12,input12,grant12,out12,put12,image13,input13,grant13,out13,put13,image14,input14,grant14,out14,put14,image15,input15,grant15,out15,put15,image16]
  obtain ⟨ok,traceEq,pc,mem⟩ := loc
  have run := ok.run
  rw [traceEq] at run
  refine ⟨_,run,pc,r.running,mem,r.ctx,?_⟩
  intro i h
  simp [xs,roll,scalar,State.setPC,State.setMem,State.writeReg64,RegFile.write,h,r.regs i h]

end Libp2p.QuicConfig.ARM64
