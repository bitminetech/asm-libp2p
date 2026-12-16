import Proofs.GSRpcX86_64Check
namespace Libp2p.GSRpc.X86_64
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

theorem inHeader (e : Boundary r b s q) (nz : chunk q ≠ 0) (i : Nat) (hi : i < (header q).length) :
    Writable r s q (origin s q+word i) :=
  ⟨payloadOwned e.valid nz hi,e.headerWrite nz i hi⟩

theorem outerLastRun (e : Boundary r b s q) {p w : Word} {m : Mem}
    (h : Writing s t (b+94) p w m) (st : Stable (owned s q) s.mem m)
    (can : Writable r s q p) (size :  w < 128) :
    ∃ u, Segment r b t (outerLast b p) u ∧ Writing s u (b+130) (p+1) w (Mem.write m p (w.truncate 8)) := by
  obtain ⟨⟨ip,live,regs,stk,ar,z,mem⟩,pt,d⟩ := h
  have im := loaded e st
  have im1 := loaded e (byteStable st (a:=p) (.inr (.inl can.1)) (w.truncate 8))
  have grant := can.2
  have jump := e.c124
  have back := e.c94
  rw [BitVec.lt_def] at size
  change w.toNat < 128 at size
  simp [word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,BitVec.truncate,Kept] at ip live stk ar z mem im im1 pt d grant jump back regs
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 57) := [26, 27, 34, 35]
  have all : Located b t path ∧ trace t path = outerLast b p ∧
      (∀ o ∈ outerLast b p, permits r o) ∧
      Writing s (roll t path) (b+130) (p+1) w (Mem.write m p (w.truncate 8)) := by
    simp [path,trace,Located,roll,effect,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,ar,z,mem,im,im1,pt,d,grant,jump,back,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,size,Ready,Writing,outerLast]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem outerMoreRun (e : Boundary r b s q) {p w : Word} {m : Mem}
    (h : Writing s t (b+94) p w m) (st : Stable (owned s q) s.mem m)
    (can : Writable r s q p) (size : ¬w < 128) :
    ∃ u, Segment r b t (outerMore b p) u ∧ Writing s u (b+94) (p+1) (w >>> 7) (Mem.write m p ((w ||| 128).truncate 8)) := by
  obtain ⟨⟨ip,live,regs,stk,ar,z,mem⟩,pt,d⟩ := h
  have im := loaded e st
  have im1 := loaded e (byteStable st (a:=p) (.inr (.inl can.1)) ((w ||| 128).truncate 8))
  have grant := can.2
  have jump := e.c124
  have back := e.c94
  rw [BitVec.lt_def] at size
  change ¬w.toNat < 128 at size
  simp [word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,BitVec.truncate,Kept] at ip live stk ar z mem im im1 pt d grant jump back regs
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 57) := [26, 27, 28, 29, 30, 31, 32, 33]
  have all : Located b t path ∧ trace t path = outerMore b p ∧
      (∀ o ∈ outerMore b p, permits r o) ∧
      Writing s (roll t path) (b+94) (p+1) (w >>> 7) (Mem.write m p ((w ||| 128).truncate 8)) := by
    simp [path,trace,Located,roll,effect,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,ar,z,mem,im,im1,pt,d,grant,jump,back,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,size,Ready,Writing,outerMore]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem innerLastRun (e : Boundary r b s q) {p w : Word} {m : Mem}
    (h : Writing s t (b+152) p w m) (st : Stable (owned s q) s.mem m)
    (can : Writable r s q p) (size :  w < 128) :
    ∃ u, Segment r b t (innerLast b p) u ∧ Writing s u (b+188) (p+1) w (Mem.write m p (w.truncate 8)) := by
  obtain ⟨⟨ip,live,regs,stk,ar,z,mem⟩,pt,d⟩ := h
  have im := loaded e st
  have im1 := loaded e (byteStable st (a:=p) (.inr (.inl can.1)) (w.truncate 8))
  have grant := can.2
  have jump := e.c182
  have back := e.c152
  rw [BitVec.lt_def] at size
  change w.toNat < 128 at size
  simp [word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,BitVec.truncate,Kept] at ip live stk ar z mem im im1 pt d grant jump back regs
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 57) := [42, 43, 50, 51]
  have all : Located b t path ∧ trace t path = innerLast b p ∧
      (∀ o ∈ innerLast b p, permits r o) ∧
      Writing s (roll t path) (b+188) (p+1) w (Mem.write m p (w.truncate 8)) := by
    simp [path,trace,Located,roll,effect,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,ar,z,mem,im,im1,pt,d,grant,jump,back,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,size,Ready,Writing,innerLast]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem innerMoreRun (e : Boundary r b s q) {p w : Word} {m : Mem}
    (h : Writing s t (b+152) p w m) (st : Stable (owned s q) s.mem m)
    (can : Writable r s q p) (size : ¬w < 128) :
    ∃ u, Segment r b t (innerMore b p) u ∧ Writing s u (b+152) (p+1) (w >>> 7) (Mem.write m p ((w ||| 128).truncate 8)) := by
  obtain ⟨⟨ip,live,regs,stk,ar,z,mem⟩,pt,d⟩ := h
  have im := loaded e st
  have im1 := loaded e (byteStable st (a:=p) (.inr (.inl can.1)) ((w ||| 128).truncate 8))
  have grant := can.2
  have jump := e.c182
  have back := e.c152
  rw [BitVec.lt_def] at size
  change ¬w.toNat < 128 at size
  simp [word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,BitVec.truncate,Kept] at ip live stk ar z mem im im1 pt d grant jump back regs
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 57) := [42, 43, 44, 45, 46, 47, 48, 49]
  have all : Located b t path ∧ trace t path = innerMore b p ∧
      (∀ o ∈ innerMore b p, permits r o) ∧
      Writing s (roll t path) (b+152) (p+1) (w >>> 7) (Mem.write m p ((w ||| 128).truncate 8)) := by
    simp [path,trace,Located,roll,effect,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,ar,z,mem,im,im1,pt,d,grant,jump,back,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,size,Ready,Writing,innerMore]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.GSRpc.X86_64
