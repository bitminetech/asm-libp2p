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

theorem group0 (e : CallBoundary b s q) (r : Ready b s t q 0 0) :
    ∃ u, Segment b t [(b,[]),
    (b+4,[.write ((arg s)+0) 8]),
    (b+8,[]),
    (b+12,[.write ((arg s)+8) 8]),
    (b+16,[.read ((ptr s)+8) 8]),
    (b+20,[.write ((arg s)+16) 8]),
    (b+24,[.read ((ptr s)+16) 8]),
    (b+28,[.write ((arg s)+24) 8])] u ∧ Ready b s u q 32 4 := by
  let xs : List (Fin 48) := [0, 1, 2, 3, 4, 5, 6, 7]
  have m := r.mem
  have st := r.pcEq
  have f := r.regs 0#5 (by decide)
  have g := r.regs 1#5 (by decide)
  have out0 := e.write 0 (by decide)
  have put0 : Memory.write64 s.mem ((arg s)+word 0) (field q 0) = stage s q 1 := rfl
  have image1 := loaded e (stable s q 1 (by decide))
  have out1 : (stage s q 1).canWrite ((arg s)+word 8) 8 = true := by rw [(stable s q 1 (by decide)).2.2.1]; exact e.write 1 (by decide)
  have put1 : Memory.write64 (stage s q 1) ((arg s)+word 8) (field q 1) = stage s q 2 := rfl
  have image2 := loaded e (stable s q 2 (by decide))
  have input2 := stageInput e 2 (by decide) 8 (by decide) (by decide)
  have grant2 := (stable s q 2 (by decide)).2.1 _ _ (e.read 8 (by decide) (by decide))
  have out2 : (stage s q 2).canWrite ((arg s)+word 16) 8 = true := by rw [(stable s q 2 (by decide)).2.2.1]; exact e.write 2 (by decide)
  have put2 : Memory.write64 (stage s q 2) ((arg s)+word 16) (field q 2) = stage s q 3 := rfl
  have image3 := loaded e (stable s q 3 (by decide))
  have input3 := stageInput e 3 (by decide) 16 (by decide) (by decide)
  have grant3 := (stable s q 3 (by decide)).2.1 _ _ (e.read 16 (by decide) (by decide))
  have out3 : (stage s q 3).canWrite ((arg s)+word 24) 8 = true := by rw [(stable s q 3 (by decide)).2.2.1]; exact e.write 3 (by decide)
  have put3 : Memory.write64 (stage s q 3) ((arg s)+word 24) (field q 3) = stage s q 4 := rfl
  have image4 := loaded e (stable s q 4 (by decide))
  change t.mem = s.mem at m
  simp [field,word,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at st out0 put0 image1 out1 put1 image2 input2 grant2 out2 put2 image3 input3 grant3 out3 put3 image4
  have loc : Located b t xs ∧ trace b t xs = [(b,[]),
    (b+4,[.write ((arg s)+0) 8]),
    (b+8,[]),
    (b+12,[.write ((arg s)+8) 8]),
    (b+16,[.read ((ptr s)+8) 8]),
    (b+20,[.write ((arg s)+16) 8]),
    (b+24,[.read ((ptr s)+16) 8]),
    (b+28,[.write ((arg s)+24) 8])] ∧
      (roll b t xs).pc = b+word 32 ∧ (roll b t xs).mem = stage s q 4 := by
    simp [xs,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      RegFile.read,RegFile.write,Reg.xzr,allowed,half,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      st,r.running,e.code,word,m,f,g,
      out0,put0,image1,out1,put1,image2,input2,grant2,out2,put2,image3,input3,grant3,out3,put3,image4]
  obtain ⟨ok,traceEq,pc,mem⟩ := loc
  have run := ok.run
  rw [traceEq] at run
  refine ⟨_,run,pc,r.running,mem,r.ctx,?_⟩
  intro i h
  simp [xs,roll,scalar,State.setPC,State.setMem,State.writeReg64,RegFile.write,h,r.regs i h]

end Libp2p.QuicConfig.ARM64
