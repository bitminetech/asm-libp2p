import Proofs.GSRpcX86_64Emit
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




theorem writeKeyRun (e : Boundary r b s q) {p w : Word} {m : Mem}
    (h : Writing s t (b+130) p w m) (st : Stable (owned s q) s.mem m)
    (lt : Stable (stateBytes s q) (allocated b s q) m) (can : Writable r s q p) :
    ∃ u, Segment r b t (writeKey b s p) u ∧ Writing s u (b+152) (p+1) q.length (Mem.write m p ((tag q).truncate 8)) := by
  obtain ⟨⟨ip,live,regs,stk,ar,z,mem⟩,pt,d⟩ := h
  have im := loaded e st
  have im1 := loaded e (byteStable st (a:=p) (.inr (.inl can.1)) ((tag q).truncate 8))
  have part1 := (pieces e lt).1
  have st1 := byteStable lt (a:=p) can.1 ((tag q).truncate 8)
  have part2 := (pieces e st1).2
  have rr := (e.request 24 (by decide) (by decide)).1
  have rr1 := (e.request 16 (by decide) (by decide)).1
  have grant := can.2
  simp [word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,tag,PBHead.callerKey,BitVec.truncate,Kept] at ip live stk ar z mem pt d im im1 part1 part2 rr rr1 grant regs
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 57) := [36, 37, 38, 39, 40, 41]
  have all : Located b t path ∧ trace t path = writeKey b s p ∧
      (∀ o ∈ writeKey b s p, permits r o) ∧
      Writing s (roll t path) (b+152) (p+1) q.length (Mem.write m p ((tag q).truncate 8)) := by
    simp [path,trace,Located,roll,effect,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,ar,z,mem,pt,d,im,im1,part1,part2,rr,rr1,grant,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,Ready,Writing,writeKey,tag,PBHead.callerKey,BitVec.truncate]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem finishBytesRun (e : Boundary r b s q) {p w : Word} {m : Mem}
    (h : Writing s t (b+188) p w m) (st : Stable (owned s q) s.mem m) :
    ∃ u, Segment r b t (finishBytes b) u ∧ Ready s u (b+191) (p-s.regs.rdi) m := by
  obtain ⟨⟨ip,live,regs,stk,ar,z,mem⟩,pt,d⟩ := h
  have im := loaded e st
  simp [word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,tag,PBHead.callerKey,BitVec.truncate,Kept] at ip live stk ar z mem pt d im regs
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 57) := [52]
  have all : Located b t path ∧ trace t path = finishBytes b ∧
      (∀ o ∈ finishBytes b, permits r o) ∧
      Ready s (roll t path) (b+191) (p-s.regs.rdi) m := by
    simp [path,trace,Located,roll,effect,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,ar,z,mem,pt,d,im,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,Ready,Writing,finishBytes,BitVec.truncate]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.GSRpc.X86_64
