import Proofs.GSSendPruneX86_64CopyRun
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

theorem writeBackoffRun (e : Boundary r b s q) (z : Reserved b s q) (nz : place q ≠ 0) {p w : Word} {m : Mem}
    (h : Copying s t (b+274) w p 0 m) (lt : Partial b s q m) (can : Target s.regs.rdi q p) :
    ∃ u, Segment r b t (writeBackoff b s p) u ∧ Writing s u (b+285) (p+1) q.seconds (Mem.write m p 24) := by
  obtain ⟨⟨ip,live,regs,stk,ar,off,mem⟩,pt,d,len⟩ := h
  have st := lt.full e z nz
  have lt1 : Partial b s q (Mem.write m p 24) := byteStable lt can 24
  have st1 := lt1.full e z nz
  have im := fullImage e st
  have im1 := fullImage e st1
  have part1 := lt1.seconds e z nz
  have rr := (e.request 64 (by decide) (by decide)).1
  have g0 := rr
  have g2 := (writable e nz can).2
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,topicSlot,source,origin,atPayload,GSSendPrune.address,Kept] at ip live stk regs mem ar off im im1 pt part1 g0 g2
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 94) := [75, 76, 77]
  have all : Located b t path ∧ trace t path = writeBackoff b s p ∧
      (∀ o ∈ writeBackoff b s p, permits r o) ∧
      Writing s (roll t path) (b+285) (p+1) q.seconds (Mem.write m p 24) := by
    simp [path,trace,Located,roll,effect,regular,jump30,jump26,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,mem,ar,off,im,im1,pt,part1,g0,g2,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,writeBackoff,Cursor,Writing,topicSlot,source,origin,atPayload,GSSendPrune.address]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem backoffLastRun (e : Boundary r b s q) {p w : Word} {m : Mem}
    (h : Writing s t (b+285) p w m) (st : Stable (footprint s q) s.mem m)
    (can : Writable r s q p) (size :  w < 128) :
    ∃ u, Segment r b t (backoffLast b p) u ∧ Writing s u (b+321) (p+1) w (Mem.write m p (w.truncate 8)) := by
  obtain ⟨⟨ip,live,regs,stk,ar,z,mem⟩,pt,d⟩ := h
  have im := fullImage e st
  have im1 := fullImage e (byteStable st (a:=p) (.inl (.inr (.inl can.1))) (w.truncate 8))
  have grant := can.2
  have jump := e.c315
  have back := e.c285
  rw [BitVec.lt_def] at size
  change w.toNat < 128 at size
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,BitVec.truncate,Kept] at ip live stk ar z mem im im1 pt d grant jump back regs
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 94) := [78, 79, 86, 87]
  have all : Located b t path ∧ trace t path = backoffLast b p ∧
      (∀ o ∈ backoffLast b p, permits r o) ∧
      Writing s (roll t path) (b+321) (p+1) w (Mem.write m p (w.truncate 8)) := by
    simp [path,trace,Located,roll,effect,regular,jump30,jump26,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,ar,z,mem,im,im1,pt,d,grant,jump,back,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,size,Cursor,Writing,backoffLast]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem backoffMoreRun (e : Boundary r b s q) {p w : Word} {m : Mem}
    (h : Writing s t (b+285) p w m) (st : Stable (footprint s q) s.mem m)
    (can : Writable r s q p) (size : ¬w < 128) :
    ∃ u, Segment r b t (backoffMore b p) u ∧ Writing s u (b+285) (p+1) (w >>> 7) (Mem.write m p ((w ||| 128).truncate 8)) := by
  obtain ⟨⟨ip,live,regs,stk,ar,z,mem⟩,pt,d⟩ := h
  have im := fullImage e st
  have im1 := fullImage e (byteStable st (a:=p) (.inl (.inr (.inl can.1))) ((w ||| 128).truncate 8))
  have grant := can.2
  have jump := e.c315
  have back := e.c285
  rw [BitVec.lt_def] at size
  change ¬w.toNat < 128 at size
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,BitVec.truncate,Kept] at ip live stk ar z mem im im1 pt d grant jump back regs
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 94) := [78, 79, 80, 81, 82, 83, 84, 85]
  have all : Located b t path ∧ trace t path = backoffMore b p ∧
      (∀ o ∈ backoffMore b p, permits r o) ∧
      Writing s (roll t path) (b+285) (p+1) (w >>> 7) (Mem.write m p ((w ||| 128).truncate 8)) := by
    simp [path,trace,Located,roll,effect,regular,jump30,jump26,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,ar,z,mem,im,im1,pt,d,grant,jump,back,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,size,Cursor,Writing,backoffMore]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

open GSRpc (Encoding writes emit)
theorem backoffEmit (e : Boundary r b s q) {p w : Word} {xs : List Byte} {m : Mem} (enc : Encoding w xs)
    (h : Writing s t (b+285) p w m) (st : Stable (footprint s q) s.mem m)
    (can : ∀ i < xs.length, Writable r s q (p+word i)) :
    ∃ u y, Segment r b t (writes (backoffMore b) (backoffLast b) p xs.length) u ∧
      Writing s u (b+321) (p+word xs.length) y (emit Mem.write p m xs) := by
  induction enc generalizing t p m with
  | last w small =>
    have first : Writable r s q p := by simpa [word,GSRpc.word,GSAlloc.word] using can 0 (by simp)
    obtain ⟨u,path,done⟩ := backoffLastRun e h st first small
    exact ⟨u,w,path,done⟩
  | more w large enc ih =>
    rename_i tail
    have first : Writable r s q p := by simpa [word,GSRpc.word,GSAlloc.word] using can 0 (by simp)
    obtain ⟨u,path,next⟩ := backoffMoreRun e h st first large
    have rest : ∀ i < tail.length, Writable r s q (p+1+word i) := by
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


end Libp2p.GSSendPrune.X86_64
