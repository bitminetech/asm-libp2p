import Proofs.HeapFreeARM64Memory
import Models.HeapFreeARM64Path

namespace Libp2p.HeapFree.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable)
open VarintLength.ARM64 (ambient)
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {k : Block} {r : Chain} {m n : Memory}

theorem checkEnter (e : CallBoundary b s q) :
    ∃ t, Checked b s q s (enter b (arg s)) t ∧ Ready b s t q (if q.offset = 0 then 220 else 8) ∧
      t.mem = s.mem ∧ ptr t = ptr s ∧ t.readReg64 .x3 = q.offset := by
  have req := e.request
  have input := e.fields.1
  have intact := Stable.refl (owned s q) s.mem
  let xs : List (Fin 57) := [0, 1]
  simp [State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13] at  req input
  have loc : Located b s xs := by
    simp [xs,roll,scalar,address,r64,State.setPC,State.setPState,State.setMem,State.writeReg64,RegFile.write,
      State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13,Located,allowed,e.start,e.running,e.code,req,input]
  have val : trace b s xs = enter b (arg s) := by
    simp [trace,accesses,instructions,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,enter,xs,roll,scalar,address,r64,State.setPC,State.setPState,State.setMem,State.writeReg64,RegFile.write,
      State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13,e.start,e.running,e.code,req,input]

  refine ⟨roll b s xs,⟨val ▸ loc.run,by simp [Safe,enter,Inside]⟩,⟨?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp [xs,roll,scalar,address,r64,State.setPC,State.setPState,State.setMem,State.writeReg64,RegFile.write,
      State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13,e.running,input]
  all_goals split <;> first | rfl | exact e.running | exact intact

theorem checkLeave (e : CallBoundary b s q) (h : Ready b s t q 220) :
    ∃ u, Checked b s q t (leave b) u ∧ u.mem = t.mem ∧ ptr u = 0 ∧
      u.pc = t.readReg64 .lr := by
  have im := loaded e h.intact
  let xs : List (Fin 57) := [55, 56]
  have loc : Located b t xs := by
    simp [xs,roll,scalar,address,r64,State.setPC,State.setPState,State.setMem,State.writeReg64,RegFile.write,
      State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13,Located,allowed,h.live,h.code,im]
  have val : trace b t xs = leave b := by
    simp [trace,accesses,instructions,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,leave,xs,roll,scalar,address,r64,State.setPC,State.setPState,State.setMem,State.writeReg64,RegFile.write,
      State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13,h.live,h.code,im]

  exact ⟨roll b t xs,⟨val ▸ loc.run,by simp [Safe,leave]⟩,rfl,rfl,rfl⟩

end Libp2p.HeapFree.ARM64
