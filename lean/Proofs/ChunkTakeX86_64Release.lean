import Proofs.OnStreamCloseX86_64Ready
import Proofs.ChunkTakeX86_64Book

namespace Libp2p.ChunkTake.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem release (e : Boundary r b s q) (allSent : complete q) (h : Booked b s t q) :
    ∃ u, Segment r b t (removeHead b s q ++ (if q.next = -1 then clearTail b s q else []) ++ releasePhase b s) u ∧ Args b s u q := by
  obtain ⟨live,⟨k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11⟩,sp,pt,ar,mem,ip,streamReg,ck⟩ := h
  rw [if_pos allSent] at ip
  have st := widen (updatedOk s q) (within e)
  have im := loaded e st
  have n := chunkCell e.valid s.regs.rdi 0 (by decide) (by decide)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at n
  have c1 := streamCell e.valid s.regs.rdi 88 (by decide) (by decide)
  have c2 := streamCell e.valid s.regs.rdi 96 (by decide) (by decide)
  have st1 := st.word (p:=stream s.regs.rdi q+88) (v:=q.next) (fun _ h => .inr (.inl (cellBytes c1 h)))
  have st2 := st1.word (p:=stream s.regs.rdi q+96) (v:=q.next) (fun _ h => .inr (.inl (cellBytes c2 h)))
  have im1 := loaded e st1
  have im2 := loaded e st2
  have h0 := nextWord e

  have g0 := (grantCell e n).1
  have g1 := (grantCell e c1).2
  have g2 := (grantCell e c2).2
  have can : canonical (b+132#64) = true := e.c132
  have target := e.canonicalLeaf
  have gw := (e.stack _ (.inl rfl)).2
  simp [read,write,slot,chunk,stream,source,dest,word,HeapFree.word,BitVec.add_assoc,frame,BitVec.sub_eq_add_neg] at im1 im2 g0 g1 g2 h0 ip sp pt ar streamReg ck target gw
  by_cases last : q.next = -1
  · rw [if_pos last]
    simp at last
    rw [last] at im1 im2 h0
    let path : List (Fin 44) := [36, 37, 38, 39, 40, 41]
    have all : Located b t path ∧ trace t path = removeHead b s q ++ clearTail b s q ++ releasePhase b s ∧
        (∀ o ∈ removeHead b s q ++ clearTail b s q ++ releasePhase b s, permits r o) ∧
        (roll t path).rip = b-42752 ∧ (roll t path).ms = none ∧ (roll t path).mem = saved b s q ∧ Kept s (roll t path) ∧
        (roll t path).regs.rsp = frame s ∧ (roll t path).regs.rdi = s.regs.rdi ∧ (roll t path).regs.rsi = s.regs.rsi := by
      simp [path,trace,Located,roll,effect,plus,store,load,shiftRight,branch,cmp,zero,
        permits,observationAt,instructions,sites,offsets,Kept,
        Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
        Cpu.undefBit,Value.writeView,ret,e.codeImage,e.entry,e.live,below,
        PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
        ShellSize.X86_64.trunc_quad,read,write,slot,chunk,stream,source,dest,word,HeapFree.word,BitVec.add_assoc,
        saved,detach,removeHead,clearTail,releasePhase,im,last,BitVec.sub_eq_add_neg,im1,im2,g0,g1,g2,h0,ip,sp,pt,ar,streamReg,ck,target,gw,live,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,sp,pt,ar,mem,ip,streamReg,ck,can,target,gw,callEffect,frame,removed]
    obtain ⟨l,tr,ok,ip,v,mem,regs,sp,pt,ar⟩ := all
    exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),⟨ip,v,mem,regs,sp,pt,ar⟩⟩
  · rw [if_neg last]
    simp at last
    let path : List (Fin 44) := [36, 37, 38, 39, 41]
    have all : Located b t path ∧ trace t path = removeHead b s q ++ [] ++ releasePhase b s ∧
        (∀ o ∈ removeHead b s q ++ [] ++ releasePhase b s, permits r o) ∧
        (roll t path).rip = b-42752 ∧ (roll t path).ms = none ∧ (roll t path).mem = saved b s q ∧ Kept s (roll t path) ∧
        (roll t path).regs.rsp = frame s ∧ (roll t path).regs.rdi = s.regs.rdi ∧ (roll t path).regs.rsi = s.regs.rsi := by
      simp [path,trace,Located,roll,effect,plus,store,load,shiftRight,branch,cmp,zero,
        permits,observationAt,instructions,sites,offsets,Kept,
        Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
        Cpu.undefBit,Value.writeView,ret,e.codeImage,e.entry,e.live,below,
        PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
        ShellSize.X86_64.trunc_quad,read,write,slot,chunk,stream,source,dest,word,HeapFree.word,BitVec.add_assoc,
        saved,detach,removeHead,clearTail,releasePhase,im,last,BitVec.sub_eq_add_neg,im1,im2,g0,g1,g2,h0,ip,sp,pt,ar,streamReg,ck,target,gw,live,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,sp,pt,ar,mem,ip,streamReg,ck,can,target,gw,callEffect,frame,removed]
    obtain ⟨l,tr,ok,ip,v,mem,regs,sp,pt,ar⟩ := all
    exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),⟨ip,v,mem,regs,sp,pt,ar⟩⟩

end Libp2p.ChunkTake.X86_64
