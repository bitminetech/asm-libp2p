import Proofs.HeapFreeARM64Flags

namespace Libp2p.HeapFree.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable)
open VarintLength.ARM64 (ambient)
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {k : Block} {r : Chain} {m n : Memory}

theorem runDetach11 (e : CallBoundary b s q) (h : Loop b s t q k 100)
    (fit : k.InHeap q) (l : Linked q k.order k.buddy)
    (hd : Holds t.mem.read64 (ptr s) (joinFields q k))
    (buddy : t.readReg64 .x8 = word k.buddy)
    (addressOf : t.readReg64 .x9 = ptr s+word (q.start+k.buddy))
    {x : Nat} (hp : q.prev k.buddy = some x)
    {y : Nat} (hn : q.next k.buddy = some y) :
    ∃ u, Checked b s q t (detach b (ptr s) q k ++ adjust b (ptr s) q k ++ promote b) u ∧
      Loop b s u q k.parent 68 ∧ u.mem = applyEdits Memory.write64 (ptr s) t.mem (unlink q k) := by
  let xs : List (Fin 57) := [25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43]
  have v := e.valid
  have hdr := inside l.1
  have s0 := slotTag v hdr
  have s1 := slotBlock v hdr 8 (by decide) (by decide)
  have s2 := slotBlock v hdr 16 (by decide) (by decide)
  have im := loaded e h.intact
  have g0 := (rights e h.intact s0).2
  have g1 := (rights e h.intact s1).1
  have g2 := (rights e h.intact s2).1
  have nxt := hd.cons.2.cons.1
  have prv := hd.cons.2.cons.2.cons.1
  have m1 := store h.intact s0 (word k.order)
  have im1 := loaded e m1

  have prev := l.2.1
  rw [hp] at prev
  have pn := notNil v (inside prev.1)
  have s3 := slotBlock v (inside prev.1) 8 (by decide) (by decide)

  have g3 := (rights e m1 s3).2
  have m2 := store m1 s3 (link (q.next k.buddy))
  have im2 := loaded e m2

  have next := l.2.2.1
  rw [hn] at next
  have nn := notNil v (inside next.1)
  have s4 := slotBlock v (inside next.1) 16 (by decide) (by decide)
  have g4 := (rights e m2 s4).2
  have m3 := store m2 s4 (link (q.prev k.buddy))
  have im3 := loaded e m3

  have pp := parentPos v fit hdr
  have oo : word k.order+1 = word k.parent.order := (BitVec.ofNat_add ..).symm
  have heap := h.heap
  have pos := h.pos
  have size := h.size
  have cap := h.cap
  have order := h.order
  have list := h.list
  have mask := h.mask
  simp [State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13,hp,hn,link,nilLink] at heap pos size cap order list mask im1 im2 m1 m2 g0 g1 g2 g3 prv nxt addressOf buddy g4 im3 m3 pp pn nn
  have loc : Located b t xs := by
    simp [xs,roll,scalar,address,r64,State.setPC,State.setPState,State.setMem,State.writeReg64,RegFile.write,
      State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13,Located,allowed,h.code,h.live,im,heap,pos,size,order,list,plus,addEight,addSixteen,plus8,plus16,isNil,nilFlag,hp,hn,link,nilLink,im1,im2,m1,m2,g0,g1,g2,g3,prv,nxt,addressOf,buddy,g4,im3,m3,pn,nn]
  have val : trace b t xs = detach b (ptr s) q k ++ adjust b (ptr s) q k ++ promote b := by
    simp [trace,accesses,instructions,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,detach,adjust,promote,xs,roll,scalar,address,r64,State.setPC,State.setPState,State.setMem,State.writeReg64,RegFile.write,
      State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13,h.code,h.live,im,heap,pos,size,order,list,plus,addEight,addSixteen,plus8,plus16,isNil,nilFlag,hp,hn,link,nilLink,im1,im2,m1,m2,g0,g1,g2,g3,prv,nxt,addressOf,buddy,g4,im3,m3,pn,nn]

  refine ⟨roll b t xs,⟨val ▸ loc.run,?_⟩,⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [safeCons,safeNil,detach,adjust,promote,hp,hn,Inside]
    exact ⟨Or.inr ⟨_,s1,rfl⟩,Or.inr ⟨_,s2,rfl⟩,⟨_,s0,rfl⟩,⟨_,s3,rfl⟩,⟨_,s4,rfl⟩⟩
  all_goals simp [xs,roll,scalar,address,r64,State.setPC,State.setPState,State.setMem,State.writeReg64,RegFile.write,
      State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13,heap,pos,size,cap,order,list,mask,h.code,h.live,im,heap,pos,size,order,list,plus,addEight,addSixteen,plus8,plus16,isNil,nilFlag,hp,hn,link,nilLink,im1,im2,m1,m2,g0,g1,g2,g3,prv,nxt,addressOf,buddy,g4,im3,m3,pn,nn,applyEdits,unlink,lowerFlag,parentWidth,parentHead,pp,oo,incOrder,incHead]
  all_goals try rfl

end Libp2p.HeapFree.ARM64
