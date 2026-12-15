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

theorem checkTop (e : CallBoundary b s q) (h : Loop b s t q k 68) (fit : k.InHeap q) :
    ∃ u, Checked b s q t (top b) u ∧
      Loop b s u q k (if k.order = q.top then 176 else 80) ∧
      u.readReg64 .x13 = freeTag k.order ∧ u.mem = t.mem := by
  let xs : List (Fin 57) := [17, 18, 19]
  have heap := h.heap
  have pos := h.pos
  have size := h.size
  have cap := h.cap
  have order := h.order
  have list := h.list
  have mask := h.mask
  simp [State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13] at heap pos size cap order list mask

  have im := loaded e h.intact
  have eq := isTop e.valid fit
  have loc : Located b t xs := by
    simp [xs,roll,scalar,address,r64,State.setPC,State.setPState,State.setMem,State.writeReg64,RegFile.write,
      State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13,Located,allowed,im,h.live,h.code,size,cap,equalFlag,eq]
  have val : trace b t xs = top b := by
    simp [trace,accesses,instructions,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,top,xs,roll,scalar,address,r64,State.setPC,State.setPState,State.setMem,State.writeReg64,RegFile.write,
      State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13,im,h.live,h.code,size,cap,equalFlag,eq]

  refine ⟨roll b t xs,⟨val ▸ loc.run,by simp [Safe,top]⟩,⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals simp [xs,roll,scalar,address,r64,State.setPC,State.setPState,State.setMem,State.writeReg64,RegFile.write,
      State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13,h.live,h.intact,size,cap,equalFlag,eq,heap,pos,order,list,mask,freeTag]
  all_goals split <;> simp_all only [if_true,if_false,ite_true,ite_false] <;> first | rfl | assumption | exact h.live | exact h.intact

end Libp2p.HeapFree.ARM64
