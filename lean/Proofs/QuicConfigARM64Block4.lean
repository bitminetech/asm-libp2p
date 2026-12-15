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

theorem group4 (e : CallBoundary b s q) (r : Ready b s t q 32 4) :
    ∃ u, Segment b t [(b+32,[.read ((ptr s)+24) 8]),
    (b+36,[.write ((arg s)+32) 8]),
    (b+40,[.read ((ptr s)+32) 8]),
    (b+44,[.write ((arg s)+40) 8]),
    (b+48,[.read ((ptr s)+40) 8]),
    (b+52,[.write ((arg s)+48) 8]),
    (b+56,[.read ((ptr s)+88) 8]),
    (b+60,[.write ((arg s)+56) 8])] u ∧ Ready b s u q 64 8 := by
  let xs : List (Fin 48) := [8, 9, 10, 11, 12, 13, 14, 15]
  have m := r.mem
  have st := r.pcEq
  have f := r.regs 0#5 (by decide)
  have g := r.regs 1#5 (by decide)
  have image4 := loaded e (stable s q 4 (by decide))
  have input4 := stageInput e 4 (by decide) 24 (by decide) (by decide)
  have grant4 := (stable s q 4 (by decide)).2.1 _ _ (e.read 24 (by decide) (by decide))
  have out4 : (stage s q 4).canWrite ((arg s)+word 32) 8 = true := by rw [(stable s q 4 (by decide)).2.2.1]; exact e.write 4 (by decide)
  have put4 : Memory.write64 (stage s q 4) ((arg s)+word 32) (field q 4) = stage s q 5 := rfl
  have image5 := loaded e (stable s q 5 (by decide))
  have input5 := stageInput e 5 (by decide) 32 (by decide) (by decide)
  have grant5 := (stable s q 5 (by decide)).2.1 _ _ (e.read 32 (by decide) (by decide))
  have out5 : (stage s q 5).canWrite ((arg s)+word 40) 8 = true := by rw [(stable s q 5 (by decide)).2.2.1]; exact e.write 5 (by decide)
  have put5 : Memory.write64 (stage s q 5) ((arg s)+word 40) (field q 5) = stage s q 6 := rfl
  have image6 := loaded e (stable s q 6 (by decide))
  have input6 := stageInput e 6 (by decide) 40 (by decide) (by decide)
  have grant6 := (stable s q 6 (by decide)).2.1 _ _ (e.read 40 (by decide) (by decide))
  have out6 : (stage s q 6).canWrite ((arg s)+word 48) 8 = true := by rw [(stable s q 6 (by decide)).2.2.1]; exact e.write 6 (by decide)
  have put6 : Memory.write64 (stage s q 6) ((arg s)+word 48) (field q 6) = stage s q 7 := rfl
  have image7 := loaded e (stable s q 7 (by decide))
  have input7 := stageInput e 7 (by decide) 88 (by decide) (by decide)
  have grant7 := (stable s q 7 (by decide)).2.1 _ _ (e.read 88 (by decide) (by decide))
  have out7 : (stage s q 7).canWrite ((arg s)+word 56) 8 = true := by rw [(stable s q 7 (by decide)).2.2.1]; exact e.write 7 (by decide)
  have put7 : Memory.write64 (stage s q 7) ((arg s)+word 56) (field q 7) = stage s q 8 := rfl
  have image8 := loaded e (stable s q 8 (by decide))
  simp [field,word,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at st image4 input4 grant4 out4 put4 image5 input5 grant5 out5 put5 image6 input6 grant6 out6 put6 image7 input7 grant7 out7 put7 image8
  have loc : Located b t xs ∧ trace b t xs = [(b+32,[.read ((ptr s)+24) 8]),
    (b+36,[.write ((arg s)+32) 8]),
    (b+40,[.read ((ptr s)+32) 8]),
    (b+44,[.write ((arg s)+40) 8]),
    (b+48,[.read ((ptr s)+40) 8]),
    (b+52,[.write ((arg s)+48) 8]),
    (b+56,[.read ((ptr s)+88) 8]),
    (b+60,[.write ((arg s)+56) 8])] ∧
      (roll b t xs).pc = b+word 64 ∧ (roll b t xs).mem = stage s q 8 := by
    simp [xs,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      RegFile.read,RegFile.write,Reg.xzr,allowed,half,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      st,r.running,e.code,word,m,f,g,
      image4,input4,grant4,out4,put4,image5,input5,grant5,out5,put5,image6,input6,grant6,out6,put6,image7,input7,grant7,out7,put7,image8]
  obtain ⟨ok,traceEq,pc,mem⟩ := loc
  have run := ok.run
  rw [traceEq] at run
  refine ⟨_,run,pc,r.running,mem,r.ctx,?_⟩
  intro i h
  simp [xs,roll,scalar,State.setPC,State.setMem,State.writeReg64,RegFile.write,h,r.regs i h]

end Libp2p.QuicConfig.ARM64
