import Proofs.GSSendSubX86_64CopyRun
namespace Libp2p.GSSendSub.X86_64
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


theorem wantRun (e : Boundary r b s q) (z : Reserved b s q) (nz : place q ≠ 0) {p w : Word} {m : Mem}
    (h : Writing s t (b+270) p w m) (lt : Partial b s q m)
    (can : Offsets s.regs.rdi q p (optionBytes 3 (wants q)).length) :
    ∃ u, Segment r b t (wantCheck b s ++ (if wants q then wantWrite b p else [])) u ∧
      Writing s u (b+292) (p+word (optionBytes 3 (wants q)).length) (flag (wants q))
        (GSRpc.emit Mem.write p m (optionBytes 3 (wants q))) := by
  obtain ⟨⟨ip,live,regs,stk,ar,off,mem⟩,pt,d⟩ := h
  have st := lt.full e z nz
  have im := fullImage e st
  have part1 := lt.wants e z nz
  have rr := (e.request 64 (by decide) (by decide)).1
  have g0 := rr
  rw [wantBytes] at can ⊢
  cases hv : wants q
  · rw [hv] at part1 can
    simp only [flag,Bool.false_eq_true,↓reduceIte,List.length_cons,List.length_nil,GSRpc.emit] at can part1 ⊢
    have canJump := e.c292
    simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,topicSlot,source,origin,atPayload,GSSendSub.address,Kept] at ip live stk regs mem ar off im canJump pt part1 g0
    obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
    let path : List (Fin 94) := [74, 75, 76]
    have all : Located b t path ∧ trace t path = (wantCheck b s ++ []) ∧
        (∀ o ∈ (wantCheck b s ++ []), permits r o) ∧
        Writing s (roll t path) (b+292) (p+word 0) 0 m := by
      simp [path,trace,Located,roll,effect,regular,jump26,jump30,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
        permits,observationAt,instructions,sites,offsets,
        Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
        Cpu.undefBit,Value.writeView,ret,below,
        PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
        ShellSize.X86_64.trunc_quad,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
        ip,live,stk,mem,ar,off,im,canJump,pt,part1,g0,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,wantCheck,wantWrite,Cursor,Writing,topicSlot,source,origin,atPayload,GSSendSub.address]
    obtain ⟨l,tr,ok,rest⟩ := all
    exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩
  · rw [hv] at part1 can
    simp only [flag,Bool.false_eq_true,↓reduceIte,List.length_cons,List.length_nil,GSRpc.emit] at can part1 ⊢
    have canJump := e.c292
    have lt1 : Partial b s q (Mem.write m p 24) := byteStable lt can.head 24
    have st1 := lt1.full e z nz
    have im1 := fullImage e st1
    have lt2 : Partial b s q (Mem.write (Mem.write m p 24) (p+1) 1) := byteStable lt1 can.rest.head 1
    have im2 := fullImage e (lt2.full e z nz)
    have g1 := (writable e nz can.head).2
    have g2 := (writable e nz can.rest.head).2
    simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,topicSlot,source,origin,atPayload,GSSendSub.address,Kept] at ip live stk regs mem ar off im im1 im2 g1 g2 canJump pt part1 g0
    obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
    let path : List (Fin 94) := [74, 75, 76, 77, 78, 79, 80]
    have all : Located b t path ∧ trace t path = (wantCheck b s ++ wantWrite b p) ∧
        (∀ o ∈ (wantCheck b s ++ wantWrite b p), permits r o) ∧
        Writing s (roll t path) (b+292) (p+word 2) 1 (Mem.write (Mem.write m p 24) (p+1) 1) := by
      simp [path,trace,Located,roll,effect,regular,jump26,jump30,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
        permits,observationAt,instructions,sites,offsets,
        Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
        Cpu.undefBit,Value.writeView,ret,below,
        PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
        ShellSize.X86_64.trunc_quad,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
        ip,live,stk,mem,ar,off,im,im1,im2,g1,g2,canJump,pt,part1,g0,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,wantCheck,wantWrite,Cursor,Writing,topicSlot,source,origin,atPayload,GSSendSub.address]
    obtain ⟨l,tr,ok,rest⟩ := all
    exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.GSSendSub.X86_64
