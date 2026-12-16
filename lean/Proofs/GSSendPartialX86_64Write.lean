import Proofs.GSSendPartialX86_64Fields
namespace Libp2p.GSSendPartial.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




open GSRpc (code emit encoding emit_append)


def Loop (d : Word) (s t : Cpu) (pc a : Word) (m : Mem) :=
  Cursor d s t pc a m ∧ t.regs.rdi = eventPtr s

theorem beginWrite (e : Boundary r b s q) (z : Reserved b s q)
    (h : Ready s t (b+103) (allocated b s q) q) :
    ∃ u, Segment r b t (prepareWrite b s) u ∧ Loop s.regs.rsi s u (b+115) (origin s q) (allocated b s q) := by
  obtain ⟨⟨ip,live,regs,stk,mem⟩,ar,off⟩ := h
  have st := z.full
  have im := fullImage e st
  have pt := (pointers e z).1
  have ev := eventSaved e z
  have g0 := (e.stack _ (.inr (.inl rfl))).1
  have g1 := e.eventSlot.1
  have order := BitVec.add_comm (place q) s.regs.rdi
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept] at ip live stk regs mem ar off im pt ev g0 g1 order
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 66) := [26, 27, 28]
  have all : Located b t path ∧ trace t path = prepareWrite b s ∧
      (∀ o ∈ prepareWrite b s, permits r o) ∧
      Loop s.regs.rsi s (roll t path) (b+115) (origin s q) (allocated b s q) := by
    simp [path,trace,Located,roll,effect,regular,jump26,jump30,jump39,jump98,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,
      Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept,
      prepareWrite,Cursor,Loop,origin,GSSendPartial.address,ip,live,stk,mem,ar,off,im,pt,ev,g0,g1,order,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

variable {d x : Word} {m : Mem}

theorem writeStop (e : Boundary r b s q) (z : Reserved b s q) (nz : place q ≠ 0)
    (h : Loop d s t (b+115) x m) (lt : Partial b s q m)
    (room : Room s.regs.rsi d 0) (key : (read s.mem) (d+48) = 0) :
    ∃ u, Segment r b t (readKey b d) u ∧
      Loop d s u (b+213) x m := by
  obtain ⟨⟨ip,live,regs,stk,ar,off,mem⟩,ev⟩ := h
  have im := fullImage e (lt.full e z nz)
  obtain ⟨k,g⟩ := fieldAllocated e z nz lt room.key
  have rd := k.trans key
  have cj := e.c213
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept] at ip live stk regs mem ar off im ev rd g cj
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 66) := [29, 30, 31]
  have all : Located b t path ∧ trace t path = readKey b d ∧
      (∀ o ∈ readKey b d, permits r o) ∧
      Loop d s (roll t path) (b+213) x m := by
    simp [path,trace,Located,roll,effect,regular,jump26,jump30,jump39,jump98,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,
      Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept,
      readKey,Loop,Cursor,ip,live,stk,mem,ar,off,im,ev,rd,g,cj,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩


theorem writeStart (e : Boundary r b s q) (z : Reserved b s q) (nz : place q ≠ 0)
    (h : Loop d s t (b+115) x m) (lt : Partial b s q m)
    {f : Part} {n : Nat} (room : Room s.regs.rsi d (n+1))
    (key : (read s.mem) (d+48) = f.tag) (len : (read s.mem) (d+56) = f.size)
    (dst : Target s.regs.rdi q x) :
    ∃ u, Segment r b t (readKey b d ++ writeKey b d x) u ∧
      Writing d s u (b+134) (x+1) f.size (Mem.write m x (f.tag.truncate 8)) := by
  obtain ⟨⟨ip,live,regs,stk,ar,off,mem⟩,ev⟩ := h
  have im := fullImage e (lt.full e z nz)
  obtain ⟨k,g⟩ := fieldAllocated e z nz lt room.key
  have rd := k.trans key
  have cj := e.c213
  have ns : Partial b s q _ := byteStable lt dst (f.tag.truncate 8)
  have im1 := fullImage e (ns.full e z nz)
  obtain ⟨l,g1⟩ := fieldAllocated e z nz ns room.len
  have rl := l.trans len
  have ne : f.tag ≠ 0#64 := tagNZ f
  have ok := (writable e nz dst).2
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept] at ip live stk regs mem ar off im ev rd g cj im1 rl g1 ok
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 66) := [29, 30, 31, 32, 33, 34]
  have all : Located b t path ∧ trace t path = readKey b d ++ writeKey b d x ∧
      (∀ o ∈ readKey b d ++ writeKey b d x, permits r o) ∧
      Writing d s (roll t path) (b+134) (x+1) f.size (Mem.write m x (f.tag.truncate 8)) := by
    simp [path,trace,Located,roll,effect,regular,jump26,jump30,jump39,jump98,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,
      Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept,
      readKey,Loop,Cursor,writeKey,Writing,ne,ip,live,stk,mem,ar,off,im,ev,rd,g,cj,im1,rl,g1,ok,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem nextPart (e : Boundary r b s q) (z : Reserved b s q) (nz : place q ≠ 0)
    {j : Word} (h : Copying d s t (b+207) j x 0 m) (lt : Partial b s q m) :
    ∃ u, Segment r b t (writeNext b) u ∧ Loop (d+24) s u (b+115) x m := by
  obtain ⟨⟨ip,live,regs,stk,ar,off,mem⟩,ev,_⟩ := h
  have im := fullImage e (lt.full e z nz)
  have cj := e.c115
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept] at ip live stk regs mem ar off im ev cj
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 66) := [56, 57]
  have all : Located b t path ∧ trace t path = writeNext b ∧
      (∀ o ∈ writeNext b, permits r o) ∧
      Loop (d+24) s (roll t path) (b+115) x m := by
    simp [path,trace,Located,roll,effect,regular,jump26,jump30,jump39,jump98,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,
      Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept,
      writeNext,Cursor,Loop,ip,live,stk,mem,ar,off,im,ev,cj,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem prepareRun (e : Boundary r b s q) (z : Reserved b s q) (nz : place q ≠ 0)
    {w : Word} (h : Writing d s t (b+170) x w m) (lt : Partial b s q m)
    {f : Part} {n : Nat} (room : Room s.regs.rsi d (n+1))
    (start : (read s.mem) (d+64) = f.offset) (len : (read s.mem) (d+56) = f.size) :
    ∃ u, Segment r b t (prepareCopy b d) u ∧
      Copying d s u (b+181) (eventPtr s+f.offset) x f.size m := by
  obtain ⟨⟨ip,live,regs,stk,ar,off,mem⟩,ev,_⟩ := h
  have im := fullImage e (lt.full e z nz)
  obtain ⟨k,g⟩ := fieldAllocated e z nz lt room.off
  have rd := k.trans start
  obtain ⟨l,g1⟩ := fieldAllocated e z nz lt room.len
  have rl := l.trans len
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept] at ip live stk regs mem ar off im ev rd g rl g1
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 66) := [45, 46, 47]
  have all : Located b t path ∧ trace t path = prepareCopy b d ∧
      (∀ o ∈ prepareCopy b d, permits r o) ∧
      Copying d s (roll t path) (b+181) (eventPtr s+f.offset) x f.size m := by
    simp [path,trace,Located,roll,effect,regular,jump26,jump30,jump39,jump98,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,
      Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept,
      prepareCopy,Copying,Cursor,BitVec.add_comm f.offset,ip,live,stk,mem,ar,off,im,ev,rd,g,rl,g1,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.GSSendPartial.X86_64
