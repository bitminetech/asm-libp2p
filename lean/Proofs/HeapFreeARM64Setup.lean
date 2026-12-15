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

theorem headAddr (base : Word) (k : Nat) :
    base + 1592#64 + (word k <<< (3 : Nat)) = base + word (head k) := by
  rw [timesEight]
  exact plus base 1592 (8*k)

theorem checkPrepare (e : CallBoundary b s q) (h : Ready b s t q 8) (eq : q.block = some k)
    (mem : t.mem = s.mem) (e0 : ptr t = ptr s) (off : t.readReg64 .x3 = word (q.start+k.pos+16)) :
    ∃ u, Checked b s q t (prepare b (ptr s) q k) u ∧ Loop b s u q k 68 ∧
      u.mem = s.mem.write64 (ptr s+word usage) (word (q.used-k.size)) := by
  have v := e.valid
  have fit := (v.allocated _ eq).1
  have le := (v.allocated _ eq).2.2
  have ss := fixed v (i := 1464) (by decide) (by decide)
  have sc := fixed v (i := 1472) (by decide) (by decide)
  have su := fixed v (i := usage) (by decide) (by decide)
  have so := slotTag v fit.2.2.2.2
  have im := loaded e h.intact
  have ls := (rights e h.intact ss).1
  have lu := (rights e h.intact su).1
  have gr := (rights e h.intact su).2
  have lo := (rights e h.intact so).1
  have m1 := store h.intact su (word (q.used-k.size))
  have im1 := loaded e m1
  have lc := (rights e m1 sc).1
  have fields := e.fields.2
  rw [inputFields,eq,←mem] at fields
  have head := fields.append.1
  have rs := head.cons.1
  have ru := head.cons.2.cons.2.cons.1
  have ro := head.cons.2.cons.2.cons.2.cons.1
  have rc := (law v (ptr s) t.mem _ _ (word (q.used-k.size)) su sc (by decide)).trans head.cons.2.cons.1
  have sh := doubleShift v fit
  have re := remaining le
  have p16 : word (q.start+k.pos+16) - word q.start - 16#64 = word k.pos := position _ _
  have table := headAddr (ptr s) k.order
  let xs : List (Fin 57) := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
  simp [State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13,usage] at  e0 off ls lc lu lo rs rc ru ro gr im1 m1 table sh
  have loc : Located b t xs := by
    simp [xs,roll,scalar,address,r64,State.setPC,State.setPState,State.setMem,State.writeReg64,RegFile.write,
      State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13,Located,allowed,h.code,h.live,h.intact,im,e0,off,ls,lc,lu,lo,rs,rc,ru,ro,gr,im1,m1,plus,p16,sh,re,table]
  have val : trace b t xs = prepare b (ptr s) q k := by
    simp [trace,accesses,instructions,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,prepare,usage,xs,roll,scalar,address,r64,State.setPC,State.setPState,State.setMem,State.writeReg64,RegFile.write,
      State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13,h.code,h.live,h.intact,im,e0,off,ls,lc,lu,lo,rs,rc,ru,ro,gr,im1,m1,plus,p16,sh,re,table]

  refine ⟨roll b t xs,⟨val ▸ loc.run,?_⟩,⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [safeCons,safeNil,prepare,Inside]
    exact ⟨Or.inr ⟨_,ss,rfl⟩,Or.inr ⟨_,so,rfl⟩,Or.inr ⟨_,su,rfl⟩,⟨_,su,rfl⟩,Or.inr ⟨_,sc,rfl⟩⟩
  all_goals simp [xs,roll,scalar,address,r64,State.setPC,State.setPState,State.setMem,State.writeReg64,RegFile.write,
      State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13,h.code,h.live,h.intact,im,e0,off,ls,lc,lu,lo,rs,rc,ru,ro,gr,im1,m1,plus,p16,sh,re,table,usage]
  all_goals try rw [mem]

end Libp2p.HeapFree.ARM64
