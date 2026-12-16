import Proofs.GSSendPruneARM64CopyRun
namespace Libp2p.GSSendPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

open GSRpc (code emit encoding emit_append)

theorem writeBackoffRun (e : CallBoundary b s q) (z : Reserved b s q) (nz : place q ≠ 0) {p w : Word} {m : Memory}
    (h : Copying s t (b+280) w p 0 m) (lt : Partial b s q m) (can : Target (ptr s) q p) :
    ∃ u, Segment b t (writeBackoff b s p) u ∧ Writing s u (b+296) (p+1) q.seconds (Memory.write8 m p 24) := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,ar,off,mem⟩,pt,d,len⟩ := h
  have st := lt.full e z nz
  have lt1 : Partial b s q (Memory.write8 m p 24) := byteStable lt can 24
  have st1 := lt1.full e z nz
  have im := fullImage e st
  have im1 := fullImage e st1
  have part1 := lt1.seconds e z nz
  have rr := (e.request 64 (by decide) (by decide)).1
  have g0 := st1.2.1 _ _ rr
  have g2 := (st.2.2.1 _ _).trans (writable e nz can).2
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,topicSlot,source,origin,atPayload,GSSendPrune.address] at ip live stk env fp mem ar off im im1 pt part1 g0 g2
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 90) := [70, 71, 72, 73]
  have all : Located b t path ∧ trace b t path = writeBackoff b s p ∧
      Writing s (roll b t path) (b+296) (p+1) q.seconds (Memory.write8 m p 24) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,fp,mem,ar,off,im,im1,pt,part1,g0,g2,Kept,ambient,other,writeBackoff,Cursor,Writing,topicSlot,source,origin,atPayload,GSSendPrune.address]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 4#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem backoffLastRun (e : CallBoundary b s q) {p w : Word} {m : Memory}
    (h : Writing s t (b+296) p w m) (st : Stable (footprint s q) s.mem m)
    (can : Writable s q p) (size :  w < 128) :
    ∃ u, Segment b t (backoffLast b p) u ∧ Writing s u (b+332) (p+1) w (Memory.write8 m p (w.truncate 8)) := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,ar,z,mem⟩,pt,d⟩ := h
  have im := fullImage e st
  have im1 := fullImage e (byteStable st (a:=p) (.inl (.inr (.inl can.1))) (w.truncate 8))
  have grant := (st.2.2.1 _ _).trans can.2
  have cmpFlag : ¬128 ≤ w.toNat := by rw [BitVec.lt_def] at size; simp at size; omega
  have flag := GSAlloc.ARM64.carryFlag w 128
  simp [cmpFlag] at flag
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env fp ar z mem im im1 pt d grant
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 90) := [74, 75, 81, 82]
  have all : Located b t path ∧ trace b t path = backoffLast b p ∧
      Writing s (roll b t path) (b+332) (p+1) w (Memory.write8 m p (w.truncate 8)) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,fp,ar,z,mem,im,im1,pt,d,grant,ambient,other,Kept,flag,Cursor,Writing,backoffLast]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem backoffMoreRun (e : CallBoundary b s q) {p w : Word} {m : Memory}
    (h : Writing s t (b+296) p w m) (st : Stable (footprint s q) s.mem m)
    (can : Writable s q p) (size : ¬w < 128) :
    ∃ u, Segment b t (backoffMore b p) u ∧ Writing s u (b+296) (p+1) (w >>> 7) (Memory.write8 m p ((w ||| 128).truncate 8)) := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,ar,z,mem⟩,pt,d⟩ := h
  have im := fullImage e st
  have im1 := fullImage e (byteStable st (a:=p) (.inl (.inr (.inl can.1))) ((w ||| 128).truncate 8))
  have grant := (st.2.2.1 _ _).trans can.2
  have cmpFlag : 128 ≤ w.toNat := by rw [BitVec.lt_def] at size; simp at size; omega
  have flag := GSAlloc.ARM64.carryFlag w 128
  simp [cmpFlag] at flag
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env fp ar z mem im im1 pt d grant
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 90) := [74, 75, 76, 77, 78, 79, 80]
  have all : Located b t path ∧ trace b t path = backoffMore b p ∧
      Writing s (roll b t path) (b+296) (p+1) (w >>> 7) (Memory.write8 m p ((w ||| 128).truncate 8)) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,fp,ar,z,mem,im,im1,pt,d,grant,ambient,other,Kept,flag,Cursor,Writing,backoffMore]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

open GSRpc (Encoding writes emit)
theorem backoffEmit (e : CallBoundary b s q) {p w : Word} {xs : List Byte} {m : Memory} (enc : Encoding w xs)
    (h : Writing s t (b+296) p w m) (st : Stable (footprint s q) s.mem m)
    (can : ∀ i < xs.length, Writable s q (p+word i)) :
    ∃ u y, Segment b t (writes (backoffMore b) (backoffLast b) p xs.length) u ∧
      Writing s u (b+332) (p+word xs.length) y (emit Memory.write8 p m xs) := by
  induction enc generalizing t p m with
  | last w small =>
    have first : Writable s q p := by simpa [word,GSRpc.word,GSAlloc.word] using can 0 (by simp)
    obtain ⟨u,path,done⟩ := backoffLastRun e h st first small
    exact ⟨u,w,path,done⟩
  | more w large enc ih =>
    rename_i tail
    have first : Writable s q p := by simpa [word,GSRpc.word,GSAlloc.word] using can 0 (by simp)
    obtain ⟨u,path,next⟩ := backoffMoreRun e h st first large
    have rest : ∀ i < tail.length, Writable s q (p+1+word i) := by
      intro i hi
      simpa [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc] using can (1 + i) (by simp; omega)
    obtain ⟨v,y,finish,done⟩ := ih next (byteStable st (.inl (.inr (.inl first.1))) _) rest
    refine ⟨v,y,?_,?_⟩
    · have ne := enc.ne
      cases tail with
      | nil => contradiction
      | cons => exact path.append finish
    · rw [List.length_cons,Nat.add_comm tail.length,show word (1 + tail.length) =
        1 + word tail.length from BitVec.ofNat_add ..,← BitVec.add_assoc]
      exact done


end Libp2p.GSSendPrune.ARM64
