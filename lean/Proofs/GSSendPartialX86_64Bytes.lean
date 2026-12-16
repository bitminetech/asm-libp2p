import Proofs.GSSendPartialX86_64Fill
namespace Libp2p.GSSendPartial.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {desc : Word} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




def Writable (r : Rights) (s : Cpu) (q : Request) (p : Word) := stateBytes s q p ∧ r.write p 1

def Cursor (desc : Word) (s t : Cpu) (pc x : Word) (m : Mem) :=
  t.rip = pc ∧ t.ms = none ∧ Kept s t ∧ t.regs.rsp = slot s ∧ t.regs.rsi = desc ∧ t.regs.rdx = x ∧ t.mem = m

def Writing (desc : Word) (s t : Cpu) (pc x w : Word) (m : Mem) :=
  Cursor desc s t pc x m ∧ t.regs.rdi = eventPtr s ∧ t.regs.rcx = w

theorem outerLastRun (e : Boundary r b s q) {p w : Word} {m : Mem}
    (h : Writing desc s t (b+134) p w m) (st : Stable (footprint s q) s.mem m)
    (can : Writable r s q p) (size :  w < 128) :
    ∃ u, Segment r b t (outerLast b p) u ∧ Writing desc s u (b+170) (p+1) w (Mem.write m p (w.truncate 8)) := by
  obtain ⟨⟨ip,live,regs,stk,ar,z,mem⟩,pt,d⟩ := h
  have im := fullImage e st
  have im1 := fullImage e (byteStable st (a:=p) (.inl (.inr (.inl can.1))) (w.truncate 8))
  have grant := can.2
  have jump := e.c164
  have back := e.c134
  rw [BitVec.lt_def] at size
  change w.toNat < 128 at size
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,BitVec.truncate,Kept] at ip live stk ar z mem im im1 pt d grant jump back regs
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 66) := [35, 36, 43, 44]
  have all : Located b t path ∧ trace t path = outerLast b p ∧
      (∀ o ∈ outerLast b p, permits r o) ∧
      Writing desc s (roll t path) (b+170) (p+1) w (Mem.write m p (w.truncate 8)) := by
    simp [path,trace,Located,roll,effect,regular,jump26,jump30,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,ar,z,mem,im,im1,pt,d,grant,jump,back,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,size,Cursor,Writing,outerLast]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem outerMoreRun (e : Boundary r b s q) {p w : Word} {m : Mem}
    (h : Writing desc s t (b+134) p w m) (st : Stable (footprint s q) s.mem m)
    (can : Writable r s q p) (size : ¬w < 128) :
    ∃ u, Segment r b t (outerMore b p) u ∧ Writing desc s u (b+134) (p+1) (w >>> 7) (Mem.write m p ((w ||| 128).truncate 8)) := by
  obtain ⟨⟨ip,live,regs,stk,ar,z,mem⟩,pt,d⟩ := h
  have im := fullImage e st
  have im1 := fullImage e (byteStable st (a:=p) (.inl (.inr (.inl can.1))) ((w ||| 128).truncate 8))
  have grant := can.2
  have jump := e.c164
  have back := e.c134
  rw [BitVec.lt_def] at size
  change ¬w.toNat < 128 at size
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,BitVec.truncate,Kept] at ip live stk ar z mem im im1 pt d grant jump back regs
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 66) := [35, 36, 37, 38, 39, 40, 41, 42]
  have all : Located b t path ∧ trace t path = outerMore b p ∧
      (∀ o ∈ outerMore b p, permits r o) ∧
      Writing desc s (roll t path) (b+134) (p+1) (w >>> 7) (Mem.write m p ((w ||| 128).truncate 8)) := by
    simp [path,trace,Located,roll,effect,regular,jump26,jump30,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,ar,z,mem,im,im1,pt,d,grant,jump,back,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,size,Cursor,Writing,outerMore]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.GSSendPartial.X86_64
