import Proofs.GSSendPruneX86_64Key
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




open GSRpc (code emit encoding emit_append)

def Copying (s t : Cpu) (loc src dst n : Word) (m : Mem) :=
  Cursor s t loc dst m ∧ t.regs.rdi = s.regs.rdi ∧ t.regs.rcx = src ∧ t.regs.rax = n

theorem beginCopy (e : Boundary r b s q) (z : Reserved b s q) (nz : place q ≠ 0) {p w : Word} {m : Mem}
    (h : Writing s t (b+233) p w m) (lt : Partial b s q m) :
    ∃ u, Segment r b t (prepareCopy b s q) u ∧ Copying s u (b+248) (source s.regs.rdi q) p (count q) m := by
  obtain ⟨⟨ip,live,regs,stk,ar,off,mem⟩,pt,d⟩ := h
  have st := lt.full e z nz
  have im := fullImage e st
  have part1 := lt.topic e z nz
  have part2 := lt.countRead e nz
  have rr := (e.request 48 (by decide) (by decide)).1
  have g0 := rr
  have g1 := e.topicRead
  have order (i : Word) : q.topic + (s.regs.rdi + i) = s.regs.rdi + (q.topic + i) := by
    rw [←BitVec.add_assoc,BitVec.add_comm q.topic,BitVec.add_assoc]
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,topicSlot,source,origin,atPayload,GSSendPrune.address,Kept] at ip live stk regs mem ar off im pt part1 part2 g0 g1 order
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 94) := [63, 64, 65, 66]
  have all : Located b t path ∧ trace t path = prepareCopy b s q ∧
      (∀ o ∈ prepareCopy b s q, permits r o) ∧
      Copying s (roll t path) (b+248) (source s.regs.rdi q) p (count q) m := by
    simp [path,trace,Located,roll,effect,regular,jump30,jump26,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,mem,ar,off,im,pt,part1,part2,g0,g1,order,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,prepareCopy,Cursor,Copying,topicSlot,source,origin,atPayload,GSSendPrune.address]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem copyStep (e : Boundary r b s q) {p src n : Word} {x : Byte} {m : Mem}
    (h : Copying s t (b+248) src p n m) (st : Stable (footprint s q) s.mem m)
    (nz : n ≠ 0#64) (can : Writable r s q p) (allow : r.read src 1)
    (data : m.read src = x) :
    ∃ u, Segment r b t (copyByte b src p) u ∧ Copying s u (b+248) (src+1) (p+1) (n-1) (Mem.write m p x) := by
  obtain ⟨⟨ip,live,regs,stk,ar,off,mem⟩,pt,sr,len⟩ := h
  have im := fullImage e st
  have im1 := fullImage e (byteStable st (a:=p) (.inl (.inr (.inl can.1))) x)
  have gr := allow
  have gw := can.2
  have canJump := e.c248
  have trim : Value.trunc .d (x.setWidth 64) = x.setWidth 64 := by
    have all : ∀ a : BitVec 8, Value.trunc .d (a.setWidth 64) = a.setWidth 64 := by decide +kernel
    exact all x
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,topicSlot,source,origin,atPayload,GSSendPrune.address,Kept] at ip live stk regs mem ar off im im1 pt sr len gr gw data canJump
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 94) := [67, 68, 69, 70, 71, 72, 73, 74]
  have all : Located b t path ∧ trace t path = copyByte b src p ∧
      (∀ o ∈ copyByte b src p, permits r o) ∧
      Copying s (roll t path) (b+248) (src+1) (p+1) (n-1) (Mem.write m p x) := by
    simp [path,trace,Located,roll,effect,regular,jump30,jump26,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,mem,ar,off,im,im1,pt,sr,len,gr,gw,data,canJump,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,copyByte,Cursor,Copying,nz,trim,BitVec.truncate,topicSlot,source,origin,atPayload,GSSendPrune.address]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem copyEnd (e : Boundary r b s q) {p src : Word} {m : Mem}
    (h : Copying s t (b+248) src p 0 m) (st : Stable (footprint s q) s.mem m) :
    ∃ u, Segment r b t (copyDone b) u ∧ Copying s u (b+274) src p 0 m := by
  obtain ⟨⟨ip,live,regs,stk,ar,off,mem⟩,pt,sr,len⟩ := h
  have im := fullImage e st
  have canJump := e.c274
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,topicSlot,source,origin,atPayload,GSSendPrune.address,Kept] at ip live stk regs mem ar off im pt sr len canJump
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 94) := [67, 68]
  have all : Located b t path ∧ trace t path = copyDone b ∧
      (∀ o ∈ copyDone b, permits r o) ∧
      Copying s (roll t path) (b+274) src p 0 m := by
    simp [path,trace,Located,roll,effect,regular,jump30,jump26,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,mem,ar,off,im,pt,sr,len,canJump,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,copyDone,Cursor,Copying,topicSlot,source,origin,atPayload,GSSendPrune.address]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.GSSendPrune.X86_64
