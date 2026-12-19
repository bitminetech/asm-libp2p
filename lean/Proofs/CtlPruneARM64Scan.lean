import Proofs.CtlPruneARM64Decoder

namespace Libp2p.CtlPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem scan (e : Boundary c s) (h : Ready c s t pos f)
    (fit : pos ≤ c.a.q.input.length) {xs : List PbNext.Label}
    (sch : PbNext.Schedule (next c.a.q pos) xs) :
    ∃ u, ScanRun c pos t u xs ∧ Decoded c s u pos f := by
  have data := decoderFields (n:=pos) h.fresh h.offset h.length
  have entry := e.scanEnvironment pos fit t h.frame h.pc h.live h.sp h.link h.src h.io
    (validNext e.geometry.input fit) data
  obtain ⟨u,run,steps,abi,_,post,_⟩ := PbNext.ARM64.execute entry sch
  have frame := parserFrame (u:=u) e h post
  have effect : u.mem = PbNext.layout Arm64.Memory.write64 t.mem c.io (answer c pos) := by
    rw [post,PbNext.ARM64.result,PbNext.ARM64.arg,h.io]
    rfl
  obtain ⟨saved,fresh,reply⟩ := parserMemory (u:=u) e h effect
  have reg := abi.2.2
  have same := abi.2.1
  have status : u.status = t.status := by exact (congrArg State.status same : (ambient u).status = (ambient t).status)
  have sp : u.sp = t.sp := by exact (congrArg State.sp same : (ambient u).sp = (ambient t).sp)
  have control : retained u = retained t := by
    unfold retained ScoreMeshLeave.ARM64.retained
    rw [same]
  have vectors : u.vregs = t.vregs := by exact (congrArg State.vregs same : (ambient u).vregs = (ambient t).vregs)
  refine ⟨u,⟨entry,sch,run,steps,h.src,h.io⟩,⟨⟨⟨status.trans h.live,frame,
    ⟨control.trans h.keep.1,?_,?_⟩,saved⟩,abi.1.trans h.link,sp.trans h.sp⟩,fresh,reply⟩⟩
  · exact fun j lo hi => (reg j (by omega)).trans (h.keep.2.1 j lo hi)
  · intro j ne0 ne1
    simpa only [State.readVReg128,vectors] using h.keep.2.2 j ne0 ne1

end Libp2p.CtlPrune.ARM64
