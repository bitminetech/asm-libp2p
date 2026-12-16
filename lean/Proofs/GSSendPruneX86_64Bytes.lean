import Proofs.GSSendPruneX86_64Fill
namespace Libp2p.GSSendPrune.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




def Writable (r : Rights) (s : Cpu) (q : Request) (p : Word) := stateBytes s q p ∧ r.write p 1

def Cursor (s t : Cpu) (pc x : Word) (m : Mem) :=
  t.rip = pc ∧ t.ms = none ∧ Kept s t ∧ t.regs.rsp = slot s ∧ t.regs.rsi = s.regs.rsi ∧ t.regs.rdx = x ∧ t.mem = m

def Writing (s t : Cpu) (pc x w : Word) (m : Mem) :=
  Cursor s t pc x m ∧ t.regs.rdi = s.regs.rdi ∧ t.regs.rcx = w

theorem outerLastRun (e : Boundary r b s q) {p w : Word} {m : Mem}
    (h : Writing s t (b+143) p w m) (st : Stable (footprint s q) s.mem m)
    (can : Writable r s q p) (size :  w < 128) :
    ∃ u, Segment r b t (outerLast b p) u ∧ Writing s u (b+179) (p+1) w (Mem.write m p (w.truncate 8)) := by
  obtain ⟨⟨ip,live,regs,stk,ar,z,mem⟩,pt,d⟩ := h
  have im := fullImage e st
  have im1 := fullImage e (byteStable st (a:=p) (.inl (.inr (.inl can.1))) (w.truncate 8))
  have grant := can.2
  have jump := e.c173
  have back := e.c143
  rw [BitVec.lt_def] at size
  change w.toNat < 128 at size
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,BitVec.truncate,Kept] at ip live stk ar z mem im im1 pt d grant jump back regs
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 94) := [38, 39, 46, 47]
  have all : Located b t path ∧ trace t path = outerLast b p ∧
      (∀ o ∈ outerLast b p, permits r o) ∧
      Writing s (roll t path) (b+179) (p+1) w (Mem.write m p (w.truncate 8)) := by
    simp [path,trace,Located,roll,effect,regular,jump30,jump26,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,ar,z,mem,im,im1,pt,d,grant,jump,back,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,size,Cursor,Writing,outerLast]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem outerMoreRun (e : Boundary r b s q) {p w : Word} {m : Mem}
    (h : Writing s t (b+143) p w m) (st : Stable (footprint s q) s.mem m)
    (can : Writable r s q p) (size : ¬w < 128) :
    ∃ u, Segment r b t (outerMore b p) u ∧ Writing s u (b+143) (p+1) (w >>> 7) (Mem.write m p ((w ||| 128).truncate 8)) := by
  obtain ⟨⟨ip,live,regs,stk,ar,z,mem⟩,pt,d⟩ := h
  have im := fullImage e st
  have im1 := fullImage e (byteStable st (a:=p) (.inl (.inr (.inl can.1))) ((w ||| 128).truncate 8))
  have grant := can.2
  have jump := e.c173
  have back := e.c143
  rw [BitVec.lt_def] at size
  change ¬w.toNat < 128 at size
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,BitVec.truncate,Kept] at ip live stk ar z mem im im1 pt d grant jump back regs
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 94) := [38, 39, 40, 41, 42, 43, 44, 45]
  have all : Located b t path ∧ trace t path = outerMore b p ∧
      (∀ o ∈ outerMore b p, permits r o) ∧
      Writing s (roll t path) (b+143) (p+1) (w >>> 7) (Mem.write m p ((w ||| 128).truncate 8)) := by
    simp [path,trace,Located,roll,effect,regular,jump30,jump26,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,ar,z,mem,im,im1,pt,d,grant,jump,back,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,size,Cursor,Writing,outerMore]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem innerLastRun (e : Boundary r b s q) {p w : Word} {m : Mem}
    (h : Writing s t (b+197) p w m) (st : Stable (footprint s q) s.mem m)
    (can : Writable r s q p) (size :  w < 128) :
    ∃ u, Segment r b t (innerLast b p) u ∧ Writing s u (b+233) (p+1) w (Mem.write m p (w.truncate 8)) := by
  obtain ⟨⟨ip,live,regs,stk,ar,z,mem⟩,pt,d⟩ := h
  have im := fullImage e st
  have im1 := fullImage e (byteStable st (a:=p) (.inl (.inr (.inl can.1))) (w.truncate 8))
  have grant := can.2
  have jump := e.c227
  have back := e.c197
  rw [BitVec.lt_def] at size
  change w.toNat < 128 at size
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,BitVec.truncate,Kept] at ip live stk ar z mem im im1 pt d grant jump back regs
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 94) := [53, 54, 61, 62]
  have all : Located b t path ∧ trace t path = innerLast b p ∧
      (∀ o ∈ innerLast b p, permits r o) ∧
      Writing s (roll t path) (b+233) (p+1) w (Mem.write m p (w.truncate 8)) := by
    simp [path,trace,Located,roll,effect,regular,jump30,jump26,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,ar,z,mem,im,im1,pt,d,grant,jump,back,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,size,Cursor,Writing,innerLast]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem innerMoreRun (e : Boundary r b s q) {p w : Word} {m : Mem}
    (h : Writing s t (b+197) p w m) (st : Stable (footprint s q) s.mem m)
    (can : Writable r s q p) (size : ¬w < 128) :
    ∃ u, Segment r b t (innerMore b p) u ∧ Writing s u (b+197) (p+1) (w >>> 7) (Mem.write m p ((w ||| 128).truncate 8)) := by
  obtain ⟨⟨ip,live,regs,stk,ar,z,mem⟩,pt,d⟩ := h
  have im := fullImage e st
  have im1 := fullImage e (byteStable st (a:=p) (.inl (.inr (.inl can.1))) ((w ||| 128).truncate 8))
  have grant := can.2
  have jump := e.c227
  have back := e.c197
  rw [BitVec.lt_def] at size
  change ¬w.toNat < 128 at size
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,BitVec.truncate,Kept] at ip live stk ar z mem im im1 pt d grant jump back regs
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 94) := [53, 54, 55, 56, 57, 58, 59, 60]
  have all : Located b t path ∧ trace t path = innerMore b p ∧
      (∀ o ∈ innerMore b p, permits r o) ∧
      Writing s (roll t path) (b+197) (p+1) (w >>> 7) (Mem.write m p ((w ||| 128).truncate 8)) := by
    simp [path,trace,Located,roll,effect,regular,jump30,jump26,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,ar,z,mem,im,im1,pt,d,grant,jump,back,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,size,Cursor,Writing,innerMore]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.GSSendPrune.X86_64
