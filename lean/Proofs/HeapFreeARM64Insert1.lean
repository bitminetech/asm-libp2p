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

theorem runInsert1 (e : CallBoundary b s q) (h : Loop b s t q k 176)
    (l : Layout q (.stop k)) (old : t.mem.read64 (ptr s+word (head k.order)) = link (q.first k.order))
    (tag : t.readReg64 .x13 = freeTag k.order)
    {y : Nat} (hn : q.first k.order = some y) :
    ∃ u, Checked b s q t (prepend b (ptr s) q k ++ attach b (ptr s) q k) u ∧
      Ready b s u q 220 ∧ u.mem = applyEdits Memory.write64 (ptr s) t.mem (insert q k) := by
  let xs : List (Fin 57) := [44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54]
  have v := e.valid
  have hdr := l.1.2.2.2.2
  have s0 := slotTag v hdr
  have s1 := slotBlock v hdr 8 (by decide) (by decide)
  have s2 := slotBlock v hdr 16 (by decide) (by decide)
  have sh := slotHead v l.1
  have im := loaded e h.intact
  have rd := (rights e h.intact sh).1
  have g0 := (rights e h.intact s0).2
  have m1 := store h.intact s0 (freeTag k.order)
  have im1 := loaded e m1
  have g1 := (rights e m1 s1).2
  have m2 := store m1 s1 (link (q.first k.order))
  have im2 := loaded e m2
  have g2 := (rights e m2 s2).2
  have m3 := store m2 s2 nilLink
  have im3 := loaded e m3

  have f := inside (l.2.2 _ hn).1
  have nn := notNil v f
  have s4 := slotBlock v f 16 (by decide) (by decide)
  have g4 := (rights e m3 s4).2
  have m4 := store m3 s4 (word k.pos)
  have im4 := loaded e m4

  have gh := (rights e m4 sh).2
  have endMem := store m4 sh (word k.pos)
  have heap := h.heap
  have pos := h.pos
  have list := h.list
  simp [State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13,hn,link,nilLink] at heap pos list im1 im2 im3 rd g0 g1 g2 gh endMem old tag g4 im4 nn
  have loc : Located b t xs := by
    simp [xs,roll,scalar,address,r64,State.setPC,State.setPState,State.setMem,State.writeReg64,RegFile.write,
      State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13,Located,allowed,h.code,h.live,im,heap,pos,list,plus,plus8,plus16,isNil,hn,link,nilLink,im1,im2,im3,rd,g0,g1,g2,gh,endMem,old,tag,g4,im4,nn]
  have val : trace b t xs = prepend b (ptr s) q k ++ attach b (ptr s) q k := by
    simp [trace,accesses,instructions,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,prepend,attach,xs,roll,scalar,address,r64,State.setPC,State.setPState,State.setMem,State.writeReg64,RegFile.write,
      State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13,h.code,h.live,im,heap,pos,list,plus,plus8,plus16,isNil,hn,link,nilLink,im1,im2,im3,rd,g0,g1,g2,gh,endMem,old,tag,g4,im4,nn]

  refine ⟨roll b t xs,⟨val ▸ loc.run,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · simp [safeCons,safeNil,prepend,attach,hn,Inside]
    exact ⟨Or.inr ⟨_,sh,rfl⟩,⟨_,s0,rfl⟩,⟨_,s1,rfl⟩,⟨_,s2,rfl⟩,⟨_,s4,rfl⟩,⟨_,sh,rfl⟩⟩
  all_goals simp [xs,roll,scalar,address,r64,State.setPC,State.setPState,State.setMem,State.writeReg64,RegFile.write,
      State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13,h.code,h.live,im,heap,pos,list,plus,plus8,plus16,isNil,hn,link,nilLink,im1,im2,im3,rd,g0,g1,g2,gh,endMem,old,tag,g4,im4,nn,applyEdits,insert]
  all_goals try rfl

end Libp2p.HeapFree.ARM64
