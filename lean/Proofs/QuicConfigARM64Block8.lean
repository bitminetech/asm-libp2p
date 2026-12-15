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

theorem group8 (e : CallBoundary b s q) (r : Ready b s t q 64 8) :
    ∃ u, Segment b t [(b+64,[.read ((ptr s)+96) 8]),
    (b+68,[.write ((arg s)+64) 8]),
    (b+72,[.read ((ptr s)+712) 8]),
    (b+76,[.write ((arg s)+72) 8]),
    (b+80,[.read ((ptr s)+720) 8]),
    (b+84,[.write ((arg s)+80) 8]),
    (b+88,[.read ((ptr s)+184) 8]),
    (b+92,[.write ((arg s)+88) 8])] u ∧ Ready b s u q 96 12 := by
  let xs : List (Fin 48) := [16, 17, 18, 19, 20, 21, 22, 23]
  have m := r.mem
  have st := r.pcEq
  have f := r.regs 0#5 (by decide)
  have g := r.regs 1#5 (by decide)
  have image8 := loaded e (stable s q 8 (by decide))
  have input8 := stageInput e 8 (by decide) 96 (by decide) (by decide)
  have grant8 := (stable s q 8 (by decide)).2.1 _ _ (e.read 96 (by decide) (by decide))
  have out8 : (stage s q 8).canWrite ((arg s)+word 64) 8 = true := by rw [(stable s q 8 (by decide)).2.2.1]; exact e.write 8 (by decide)
  have put8 : Memory.write64 (stage s q 8) ((arg s)+word 64) (field q 8) = stage s q 9 := rfl
  have image9 := loaded e (stable s q 9 (by decide))
  have input9 := stageInput e 9 (by decide) 712 (by decide) (by decide)
  have grant9 := (stable s q 9 (by decide)).2.1 _ _ (e.read 712 (by decide) (by decide))
  have out9 : (stage s q 9).canWrite ((arg s)+word 72) 8 = true := by rw [(stable s q 9 (by decide)).2.2.1]; exact e.write 9 (by decide)
  have put9 : Memory.write64 (stage s q 9) ((arg s)+word 72) (field q 9) = stage s q 10 := rfl
  have image10 := loaded e (stable s q 10 (by decide))
  have input10 := stageInput e 10 (by decide) 720 (by decide) (by decide)
  have grant10 := (stable s q 10 (by decide)).2.1 _ _ (e.read 720 (by decide) (by decide))
  have out10 : (stage s q 10).canWrite ((arg s)+word 80) 8 = true := by rw [(stable s q 10 (by decide)).2.2.1]; exact e.write 10 (by decide)
  have put10 : Memory.write64 (stage s q 10) ((arg s)+word 80) (field q 10) = stage s q 11 := rfl
  have image11 := loaded e (stable s q 11 (by decide))
  have input11 := stageInput e 11 (by decide) 184 (by decide) (by decide)
  have grant11 := (stable s q 11 (by decide)).2.1 _ _ (e.read 184 (by decide) (by decide))
  have out11 : (stage s q 11).canWrite ((arg s)+word 88) 8 = true := by rw [(stable s q 11 (by decide)).2.2.1]; exact e.write 11 (by decide)
  have put11 : Memory.write64 (stage s q 11) ((arg s)+word 88) (field q 11) = stage s q 12 := rfl
  have image12 := loaded e (stable s q 12 (by decide))
  simp [field,word,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at st image8 input8 grant8 out8 put8 image9 input9 grant9 out9 put9 image10 input10 grant10 out10 put10 image11 input11 grant11 out11 put11 image12
  have loc : Located b t xs ∧ trace b t xs = [(b+64,[.read ((ptr s)+96) 8]),
    (b+68,[.write ((arg s)+64) 8]),
    (b+72,[.read ((ptr s)+712) 8]),
    (b+76,[.write ((arg s)+72) 8]),
    (b+80,[.read ((ptr s)+720) 8]),
    (b+84,[.write ((arg s)+80) 8]),
    (b+88,[.read ((ptr s)+184) 8]),
    (b+92,[.write ((arg s)+88) 8])] ∧
      (roll b t xs).pc = b+word 96 ∧ (roll b t xs).mem = stage s q 12 := by
    simp [xs,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      RegFile.read,RegFile.write,Reg.xzr,allowed,half,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      st,r.running,e.code,word,m,f,g,
      image8,input8,grant8,out8,put8,image9,input9,grant9,out9,put9,image10,input10,grant10,out10,put10,image11,input11,grant11,out11,put11,image12]
  obtain ⟨ok,traceEq,pc,mem⟩ := loc
  have run := ok.run
  rw [traceEq] at run
  refine ⟨_,run,pc,r.running,mem,r.ctx,?_⟩
  intro i h
  simp [xs,roll,scalar,State.setPC,State.setMem,State.writeReg64,RegFile.write,h,r.regs i h]

end Libp2p.QuicConfig.ARM64
