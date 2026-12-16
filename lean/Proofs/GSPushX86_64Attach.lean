import Proofs.GSPushX86_64Chunk

namespace Libp2p.GSPush.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem attach (e : Boundary r b s q) (ok : accept q)
    (h : Probe s t (b+116)) (filled : Filled s t q) :
    ∃ u, Segment r b t (attachPhase b s q) u ∧ Done b s u q := by
  let path : List (Fin 41) := [31,32,33,34,35,36]
  obtain ⟨ip,live,mem,regs,sp,pt,ar⟩ := h
  obtain ⟨st,qu,ch,ln⟩ := filled
  have lk := linkCell e.valid ok s.regs.rdi
  have tl := streamCell e.valid ok.1 s.regs.rdi 96 (by decide) (by decide)
  have bys := streamCell e.valid ok.1 s.regs.rdi 104 (by decide) (by decide)
  have init : Stable (owned s q) s.mem s.mem := fun _ _ => rfl
  have l := init.word (p:=link s.regs.rdi q) (v:=q.heap.offset)
    (fun _ h => .inr (.inl (cellBytes lk h)))
  have j := l.word (p:=stream s.regs.rdi q+96) (v:=q.heap.offset)
    (fun _ h => .inr (.inl (cellBytes tl h)))
  have c := j.word (p:=stream s.regs.rdi q+104) (v:=q.queued+q.length)
    (fun _ h => .inr (.inl (cellBytes bys h)))
  have receipt := c.word (p:=s.regs.rsi+8) (v:=1) (fun _ h => .inr (.inr h))
  have g0 := (grantCell e lk).2
  have g1 := (grantCell e tl).2
  have g2 := (grantCell e bys).2
  have g3 := e.peerWrite
  have im1 := loaded e l
  have im2 := loaded e j
  have im3 := loaded e c
  have im4 := loaded e receipt
  have can : canonical (b+152#64) = true := e.canonicalNext
  simp [slot,word,HeapFree.word,BitVec.add_assoc] at im1 im2 im3 im4 g1 g2 g3 ip sp
  have all : Located b t path ∧ trace t path = attachPhase b s q ∧
      (∀ o ∈ attachPhase b s q, permits r o) ∧
      (roll t path).rip = b+152 ∧ (roll t path).ms = none ∧
      (roll t path).mem = result b s q ∧ Kept s (roll t path) ∧
      (roll t path).regs.rsp = slot s ∧ (roll t path).regs.rax = 0#64 := by
    simp [path,attachPhase,result,reference,ok,enqueue,
      trace,Located,roll,effect,plus,store,load,shiftRight,branch,cmp,zero,
      ShellSize.X86_64.multiplied,permits,observationAt,instructions,sites,offsets,Kept,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,read,write,e.codeImage,e.entry,e.live,
      e.c139,e.c112,e.c116,e.canonicalNext,over,PeerEvict.X86_64.zeroCompare,
      HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,
      slot,record,word,HeapFree.word,chunk,BitVec.add_assoc,im1,im2,im3,im4,ip,live,mem,sp,pt,ar,st,qu,ch,ln,g0,g1,g2,g3,can,
      (show Value.trunc .d 0#64 = 0#64 by decide)]
    exact regs
  obtain ⟨l,tr,gr,ip,live,mem,regs,sp,status⟩ := all
  refine ⟨_,tr ▸ l.run e.code (tr.symm ▸ gr),⟨ip,live,mem,regs,sp,status,?_⟩⟩
  rw [mem,result,reference,if_pos ok]
  exact receipt

end Libp2p.GSPush.X86_64
