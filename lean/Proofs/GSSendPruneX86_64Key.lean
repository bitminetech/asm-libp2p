import Proofs.GSSendPruneX86_64Targets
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

theorem startValue (e : Boundary r b s q) (z : Reserved b s q) (nz : place q ≠ 0)
    (h : Ready s t (b+125) (allocated b s q) q) :
    ∃ u, Segment r b t (prepareWrite b s (origin s q)) u ∧
      Writing s u (b+143) (origin s q+1) (inner q) (Mem.write (allocated b s q) (origin s q) 34) := by
  obtain ⟨⟨ip,live,regs,stk,mem⟩,ar,off⟩ := h
  have st := z.full
  have im := fullImage e st
  have pt := (pointers e z).1
  have can := writable e nz (ranges s.regs.rdi q).1
  have st1 := byteStable st (a:=origin s q) (.inl (.inr (.inl can.1))) 34
  have im1 := fullImage e st1
  have mid : peek (Mem.write (allocated b s q) (origin s q) 34) (s.regs.rsi+56) = inner q := by
    have p := byteStable (unchanged (allocated b s q) (stateBytes s q)) (a:=origin s q) can.1 34
    exact (kept p (fun x a t => e.unaliased x (.inr t) (requestRange (j:=56) (by decide) a))).trans (z.inner e)
  have rr := (e.request 56 (by decide) (by decide)).1
  have g0 := (e.stack _ (.inr (.inl rfl))).1
  have g1 := rr
  have g2 := can.2
  have order : place q + s.regs.rdi = s.regs.rdi + place q := BitVec.add_comm ..
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,topicSlot,source,origin,atPayload,GSSendPrune.address,Kept] at ip live stk regs mem ar off im im1 pt mid g0 g1 g2 order
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 94) := [33, 34, 35, 36, 37]
  have all : Located b t path ∧ trace t path = prepareWrite b s (origin s q) ∧
      (∀ o ∈ prepareWrite b s (origin s q), permits r o) ∧
      Writing s (roll t path) (b+143) (origin s q+1) (inner q) (Mem.write (allocated b s q) (origin s q) 34) := by
    simp [path,trace,Located,roll,effect,regular,jump30,jump26,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,mem,ar,off,im,im1,pt,mid,g0,g1,g2,order,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,prepareWrite,Cursor,Writing,topicSlot,source,origin,atPayload,GSSendPrune.address]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem writeKeyRun (e : Boundary r b s q) (z : Reserved b s q) (nz : place q ≠ 0) {p w : Word} {m : Mem}
    (h : Writing s t (b+179) p w m) (lt : Partial b s q m) (can : Target s.regs.rdi q p) :
    ∃ u, Segment r b t (writeKey b s q p) u ∧ Writing s u (b+197) (p+1) (count q) (Mem.write m p 10) := by
  obtain ⟨⟨ip,live,regs,stk,ar,off,mem⟩,pt,d⟩ := h
  have st := lt.full e z nz
  have lt1 : Partial b s q (Mem.write m p 10) := byteStable lt can 10
  have st1 := lt1.full e z nz
  have im := fullImage e st
  have im1 := fullImage e st1
  have part1 := lt1.topic e z nz
  have part2 := lt1.countRead e nz
  have rr := (e.request 48 (by decide) (by decide)).1
  have g0 := rr
  have g1 := e.topicRead
  have g2 := (writable e nz can).2
  have order : q.topic + (s.regs.rdi + 16#64) = s.regs.rdi + (q.topic + 16#64) := by
    rw [←BitVec.add_assoc,BitVec.add_comm q.topic,BitVec.add_assoc]
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,topicSlot,source,origin,atPayload,GSSendPrune.address,Kept] at ip live stk regs mem ar off im im1 pt part1 part2 g0 g1 g2 order
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 94) := [48, 49, 50, 51, 52]
  have all : Located b t path ∧ trace t path = writeKey b s q p ∧
      (∀ o ∈ writeKey b s q p, permits r o) ∧
      Writing s (roll t path) (b+197) (p+1) (count q) (Mem.write m p 10) := by
    simp [path,trace,Located,roll,effect,regular,jump30,jump26,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,mem,ar,off,im,im1,pt,part1,part2,g0,g1,g2,order,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,writeKey,Cursor,Writing,topicSlot,source,origin,atPayload,GSSendPrune.address]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.GSSendPrune.X86_64
