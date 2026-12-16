import Proofs.GSSendIdsARM64Fields
namespace Libp2p.GSSendIds.ARM64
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


def Loop (d : Word) (s t : State) (pc a : Word) (m : Memory) :=
  Cursor d s t pc a m ∧ t.readReg64 .x3 = eventPtr s

theorem beginWrite (e : CallBoundary b s q) (z : Reserved b s q)
    (h : Ready s t (b+76) (allocated b s q) q) :
    ∃ u, Segment b t (prepareWrite b s) u ∧ Loop (arg s) s u (b+88) (origin s q) (allocated b s q) := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,mem⟩,ar,off⟩ := h
  have st := z.full
  have im := fullImage e st
  have pt := (pointers e z).1
  have ev := eventSaved e z
  have g0 := st.2.1 _ _ (e.stack 16 (by decide)).1
  have g1 := st.2.1 _ _ (e.stack 32 (by decide)).1
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env fp mem ar off im pt ev g0 g1 sp
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 57) := [19, 20, 21]
  have all : Located b t path ∧ trace b t path = prepareWrite b s ∧
      Loop (arg s) s (roll b t path) (b+88) (origin s q) (allocated b s q) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      prepareWrite,Cursor,Loop,origin,GSSendIds.address,ip,live,stk,env,fp,mem,ar,off,im,pt,ev,g0,g1,sp,ambient,other,Kept]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 1#5 (by decide),keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

variable {d x : Word}

theorem writeStop (e : CallBoundary b s q) (z : Reserved b s q) (nz : place q ≠ 0)
    (h : Loop d s t (b+88) x m) (lt : Partial b s q m)
    (room : Room (arg s) d 0) (key : s.mem.read64 (d+48) = 0) :
    ∃ u, Segment b t (readKey b d) u ∧
      Loop d s u (b+196) x m := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,ar,off,mem⟩,ev⟩ := h
  have im := fullImage e (lt.full e z nz)
  obtain ⟨k,g⟩ := fieldAllocated e z nz lt room.key
  have rd := k.trans key
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env fp mem ar off im ev rd g
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 57) := [22, 23]
  have all : Located b t path ∧ trace b t path = readKey b d ∧
      Loop d s (roll b t path) (b+196) x m := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      readKey,Loop,Cursor,ip,live,stk,env,fp,mem,ar,off,im,ev,rd,g,ambient,other,Kept]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 4#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩


theorem writeStart (e : CallBoundary b s q) (z : Reserved b s q) (nz : place q ≠ 0)
    (h : Loop d s t (b+88) x m) (lt : Partial b s q m)
    {f : Part} {n : Nat} (room : Room (arg s) d (n+1))
    (key : s.mem.read64 (d+48) = f.tag) (len : s.mem.read64 (d+56) = f.size)
    (dst : Target (ptr s) q x) :
    ∃ u, Segment b t (readKey b d ++ writeKey b d x) u ∧
      Writing d s u (b+108) (x+1) f.size (Memory.write8 m x (f.tag.truncate 8)) := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,ar,off,mem⟩,ev⟩ := h
  have im := fullImage e (lt.full e z nz)
  obtain ⟨k,g⟩ := fieldAllocated e z nz lt room.key
  have rd := k.trans key
  have ns : Partial b s q _ := byteStable lt dst (f.tag.truncate 8)
  have im1 := fullImage e (ns.full e z nz)
  obtain ⟨l,g1⟩ := fieldAllocated e z nz ns room.len
  have rl := l.trans len
  have ne : f.tag ≠ 0#64 := tagNZ f
  have ok := ((lt.full e z nz).2.2.1 _ _).trans (writable e nz dst).2
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env fp mem ar off im ev rd g im1 rl g1 ok
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 57) := [22, 23, 24, 25, 26]
  have all : Located b t path ∧ trace b t path = readKey b d ++ writeKey b d x ∧
      Writing d s (roll b t path) (b+108) (x+1) f.size (Memory.write8 m x (f.tag.truncate 8)) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      readKey,Loop,Cursor,writeKey,Writing,ne,ip,live,stk,env,fp,mem,ar,off,im,ev,rd,g,im1,rl,g1,ok,ambient,other,Kept]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 4#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem nextPart (e : CallBoundary b s q) (z : Reserved b s q) (nz : place q ≠ 0)
    (h : Loop d s t (b+188) x m) (lt : Partial b s q m) :
    ∃ u, Segment b t (writeNext b) u ∧ Loop (d+24) s u (b+88) x m := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,ar,off,mem⟩,ev⟩ := h
  have im := fullImage e (lt.full e z nz)
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env fp mem ar off im ev
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 57) := [47, 48]
  have all : Located b t path ∧ trace b t path = writeNext b ∧
      Loop (d+24) s (roll b t path) (b+88) x m := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      writeNext,Cursor,Loop,ip,live,stk,env,fp,mem,ar,off,im,ev,ambient,other,Kept]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 1#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem skipRun (e : CallBoundary b s q) (z : Reserved b s q) (nz : place q ≠ 0)
    {w : Word} (h : Writing d s t (b+144) x w m) (lt : Partial b s q m)
    {f : Part} {n : Nat} (room : Room (arg s) d (n+1))
    (start : s.mem.read64 (d+64) = f.offset) (zeroOffset : f.offset = 0) :
    ∃ u, Segment b t (skipCopy b d) u ∧
      Loop d s u (b+188) x m := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,ar,off,mem⟩,ev,_⟩ := h
  have im := fullImage e (lt.full e z nz)
  obtain ⟨k,g⟩ := fieldAllocated e z nz lt room.off
  have rd := (k.trans start).trans zeroOffset
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env fp mem ar off im ev rd g
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 57) := [36, 37]
  have all : Located b t path ∧ trace b t path = skipCopy b d ∧
      Loop d s (roll b t path) (b+188) x m := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      skipCopy,Loop,Cursor,ip,live,stk,env,fp,mem,ar,off,im,ev,rd,g,ambient,other,Kept]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 4#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩


theorem prepareRun (e : CallBoundary b s q) (z : Reserved b s q) (nz : place q ≠ 0)
    {w : Word} (h : Writing d s t (b+144) x w m) (lt : Partial b s q m)
    {f : Part} {n : Nat} (room : Room (arg s) d (n+1))
    (start : s.mem.read64 (d+64) = f.offset) (nonzero : f.offset ≠ 0#64) (len : s.mem.read64 (d+56) = f.size) :
    ∃ u, Segment b t (prepareCopy b d) u ∧
      Copying d s u (b+160) (eventPtr s+f.offset) x f.size m := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,ar,off,mem⟩,ev,_⟩ := h
  have im := fullImage e (lt.full e z nz)
  obtain ⟨k,g⟩ := fieldAllocated e z nz lt room.off
  have rd := k.trans start
  obtain ⟨l,g1⟩ := fieldAllocated e z nz lt room.len
  have rl := l.trans len
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env fp mem ar off im ev rd g rl g1
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 57) := [36, 37, 38, 39]
  have all : Located b t path ∧ trace b t path = prepareCopy b d ∧
      Copying d s (roll b t path) (b+160) (eventPtr s+f.offset) x f.size m := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      prepareCopy,skipCopy,nonzero,Copying,Cursor,BitVec.add_comm f.offset,ip,live,stk,env,fp,mem,ar,off,im,ev,rd,g,rl,g1,ambient,other,Kept]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.GSSendIds.ARM64
