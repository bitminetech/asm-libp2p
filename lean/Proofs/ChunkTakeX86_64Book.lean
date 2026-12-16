import Proofs.OnStreamCloseX86_64Ready
import Proofs.ChunkTakeX86_64Loop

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




def Booked (b : Word) (s t : Cpu) (q : Request) :=
  t.ms = none ∧ Kept s t ∧ t.regs.rsp = slot s ∧
    t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧
  t.mem = updated s q ∧
  t.rip = (if complete q then b+115 else b+111) ∧ t.regs.r8 = stream s.regs.rdi q ∧
  t.regs.rcx = chunk s.regs.rdi q

theorem commit (e : Boundary r b s q) {x y : Word} (h : Held s t q (b+73) x y 0)
    (mem : t.mem = copied s q) :
    ∃ u, Segment r b t (commitHead b s q) u ∧ Booked b s u q := by
  obtain ⟨ip,live,⟨k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11⟩,sp,pt,ar,ck,sent,amount,src,destPtr,val⟩ := h
  have st := copiedOk s q
  have st0 := widen st workOwned
  have im := loaded e st0
  have c1 := streamCell e.valid s.regs.rdi 104 (by decide) (by decide)
  have c2 := chunkCell e.valid s.regs.rdi 16 (by decide) (by decide)
  have st1 := st0.word (p:=s.regs.rsi+8) (v:=count q) (fun _ h => .inr (.inr (.inl h)))
  have st2 := st1.word (p:=chunk s.regs.rdi q+16) (v:=q.sent+count q)
    (fun _ h => .inr (.inl (cellBytes c2 h)))
  have im1 := loaded e st1
  have im2 := loaded e st2
  have im3 := loaded e (widen (updatedOk s q) (within e))

  have c3 := chunkCell e.valid s.regs.rdi 8 (by decide) (by decide)
  have can : canonical (b+115#64) = true := e.c115
  have addr : word q.slot + s.regs.rdi = s.regs.rdi + word q.slot := BitVec.add_comm ..
  have g1 := e.slotRead
  have g2 := (grantCell e c1).1
  have g3 := e.reportWrite
  have g4 := (grantCell e c2).2
  have g5 := (grantCell e c1).2
  have g6 := (grantCell e c3).1
  have h1 := (st.read (p:=s.regs.rsi+16) (fun _ ha h => (e.otherFields _ (workOwned _ h)).1 ha)).trans e.fields.slot
  have h2 := (st.read (p:=stream s.regs.rdi q+104) (fun _ ha => workOutside e _
    (cellBytes c1 ha))).trans e.fields.queued
  have h3 := (st.read (p:=chunk s.regs.rdi q+8) (fun _ ha => workOutside e _
    (cellBytes c3 ha))).trans e.fields.length
  simp [updated,advance,read,write,slot,chunk,stream,source,dest,word,HeapFree.word,BitVec.add_assoc] at im1 im2 im3 g1 g2 g3 g4 g5 h1 h2 g6 h3 addr ip sp ck
  let path : List (Fin 44) := [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]
  have all : Located b t path ∧ trace t path = commitHead b s q ∧
      (∀ o ∈ commitHead b s q, permits r o) ∧
      Booked b s (roll t path) q := by
    by_cases eq : q.sent+count q = q.length
    all_goals try rw [eq] at im2 im3
    all_goals simp [eq,path,trace,Located,roll,effect,plus,store,load,shiftRight,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,Kept,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,e.codeImage,e.entry,e.live,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,read,write,slot,chunk,stream,source,dest,word,HeapFree.word,BitVec.add_assoc,
      commitHead,Booked,updated,advance,complete,im,mem,ip,live,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,sp,pt,ar,ck,sent,amount,src,destPtr,val,im1,im2,im3,g1,g2,g3,g4,g5,h1,h2,g6,h3,addr,can]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.ChunkTake.X86_64
