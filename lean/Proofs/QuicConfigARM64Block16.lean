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

theorem group16 (e : CallBoundary b s q) (r : Ready b s t q 128 16) :
    ∃ u, Segment b t [(b+128,[.read ((ptr s)+768) 8]),
    (b+132,[]),
    (b+136,[.write ((arg s)+128) 8]),
    (b+140,[.read ((ptr s)+704) 8]),
    (b+144,[]),
    (b+148,[]),
    (b+152,[.write ((arg s)+136) 8]),
    (b+156,[.read ((ptr s)+760) 8]),
    (b+160,[.write ((arg s)+144) 8])] u ∧ Ready b s u q 164 19 := by
  let xs : List (Fin 48) := [32, 33, 34, 35, 36, 37, 38, 39, 40]
  have m := r.mem
  have st := r.pcEq
  have f := r.regs 0#5 (by decide)
  have g := r.regs 1#5 (by decide)
  have image16 := loaded e (stable s q 16 (by decide))
  have input16 := stageInput e 16 (by decide) 768 (by decide) (by decide)
  have grant16 := (stable s q 16 (by decide)).2.1 _ _ (e.read 768 (by decide) (by decide))
  have out16 : (stage s q 16).canWrite ((arg s)+word 128) 8 = true := by rw [(stable s q 16 (by decide)).2.2.1]; exact e.write 16 (by decide)
  have put16 : Memory.write64 (stage s q 16) ((arg s)+word 128) (field q 16) = stage s q 17 := rfl
  have image17 := loaded e (stable s q 17 (by decide))
  have input17 := stageInput e 17 (by decide) 704 (by decide) (by decide)
  have grant17 := (stable s q 17 (by decide)).2.1 _ _ (e.read 704 (by decide) (by decide))
  have out17 : (stage s q 17).canWrite ((arg s)+word 136) 8 = true := by rw [(stable s q 17 (by decide)).2.2.1]; exact e.write 17 (by decide)
  have put17 : Memory.write64 (stage s q 17) ((arg s)+word 136) (field q 17) = stage s q 18 := rfl
  have image18 := loaded e (stable s q 18 (by decide))
  have input18 := stageInput e 18 (by decide) 760 (by decide) (by decide)
  have grant18 := (stable s q 18 (by decide)).2.1 _ _ (e.read 760 (by decide) (by decide))
  have out18 : (stage s q 18).canWrite ((arg s)+word 144) 8 = true := by rw [(stable s q 18 (by decide)).2.2.1]; exact e.write 18 (by decide)
  have put18 : Memory.write64 (stage s q 18) ((arg s)+word 144) (field q 18) = stage s q 19 := rfl
  have image19 := loaded e (stable s q 19 (by decide))
  simp [field,word,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at st image16 input16 grant16 out16 put16 image17 input17 grant17 out17 put17 image18 input18 grant18 out18 put18 image19
  have loc : Located b t xs ∧ trace b t xs = [(b+128,[.read ((ptr s)+768) 8]),
    (b+132,[]),
    (b+136,[.write ((arg s)+128) 8]),
    (b+140,[.read ((ptr s)+704) 8]),
    (b+144,[]),
    (b+148,[]),
    (b+152,[.write ((arg s)+136) 8]),
    (b+156,[.read ((ptr s)+760) 8]),
    (b+160,[.write ((arg s)+144) 8])] ∧
      (roll b t xs).pc = b+word 164 ∧ (roll b t xs).mem = stage s q 19 := by
    simp [xs,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      RegFile.read,RegFile.write,Reg.xzr,allowed,half,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      st,r.running,e.code,word,m,f,g,
      image16,input16,grant16,out16,put16,image17,input17,grant17,out17,put17,image18,input18,grant18,out18,put18,image19]
  obtain ⟨ok,traceEq,pc,mem⟩ := loc
  have run := ok.run
  rw [traceEq] at run
  refine ⟨_,run,pc,r.running,mem,r.ctx,?_⟩
  intro i h
  simp [xs,roll,scalar,State.setPC,State.setMem,State.writeReg64,RegFile.write,h,r.regs i h]

end Libp2p.QuicConfig.ARM64
