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

theorem buddyWord (k : Block) : word k.pos ^^^ word k.size = word k.buddy :=
  (BitVec.ofNat_xor).symm

theorem testFlag (x y : Word) : (!(AddWithCarry64 x (~~~y) true).2.z) = decide (x ≠ y) := by
  rw [equalFlag]
  simp

theorem checkProbe (e : CallBoundary b s q) (h : Loop b s t q k 80)
    (tagged : t.readReg64 .x13 = freeTag k.order)
    (hdr : Header q k.buddy) (rTag : t.mem.read64 (ptr s+word (q.start+k.buddy)) = q.tag k.buddy) :
    ∃ u, Checked b s q t (probe b (ptr s) q k) u ∧
      Loop b s u q k (if q.tag k.buddy = freeTag k.order then 100 else 176) ∧
      u.readReg64 .x13 = freeTag k.order ∧ u.readReg64 .x8 = word k.buddy ∧
      u.readReg64 .x9 = ptr s+word (q.start+k.buddy) ∧ u.mem = t.mem := by
  have im := loaded e h.intact
  have slot := slotTag e.valid hdr
  have lx := (rights e h.intact slot).1
  have read := rTag
  have tag := tagged
  let xs : List (Fin 57) := [20, 21, 22, 23, 24]
  have heap := h.heap
  have pos := h.pos
  have size := h.size
  have cap := h.cap
  have order := h.order
  have list := h.list
  have mask := h.mask
  simp [State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13] at heap pos size cap order list mask lx read tag
  have loc : Located b t xs := by
    simp [xs,roll,scalar,address,r64,State.setPC,State.setPState,State.setMem,State.writeReg64,RegFile.write,
      State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13,Located,allowed,h.code,h.live,h.intact,im,heap,pos,size,lx,read,tag,order,mask,plus,buddyWord,equalFlag,testFlag]
  have val : trace b t xs = probe b (ptr s) q k := by
    simp [trace,accesses,instructions,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,probe,xs,roll,scalar,address,r64,State.setPC,State.setPState,State.setMem,State.writeReg64,RegFile.write,
      State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13,h.code,h.live,h.intact,im,heap,pos,size,lx,read,tag,order,mask,plus,buddyWord,equalFlag,testFlag]

  refine ⟨roll b t xs,⟨val ▸ loc.run,?_⟩,⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · simp [safeCons,safeNil,probe,Inside]
    exact Or.inr ⟨_,slot,rfl⟩
  all_goals simp [xs,roll,scalar,address,r64,State.setPC,State.setPState,State.setMem,State.writeReg64,RegFile.write,
      State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13,heap,pos,size,cap,order,list,mask,h.code,h.live,h.intact,im,heap,pos,size,lx,read,tag,order,mask,plus,buddyWord,equalFlag,testFlag,probe]
  all_goals split <;> simp_all only [if_true,if_false,ite_true,ite_false] <;> first | rfl | assumption | exact h.live | exact h.intact

end Libp2p.HeapFree.ARM64
