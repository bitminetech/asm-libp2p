import Proofs.GSPushX86_64Peer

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



theorem runSize (e : Boundary r b s q) (h : Probe s t (b+47))
    (idSlot : t.regs.rcx = q.outbound) (v : ready q) :
    ∃ u, Segment r b t (sizePhase b s q) u ∧
      Probe s u (if q.limit < q.queued then b+139 else b+83) ∧ Selected s u q := by
  let path : List (Fin 41) := [13, 14, 15, 16, 17, 18, 19, 20]

  obtain ⟨ip,live,mem,regs,sp,pt,ar⟩ := h
  have gt := (grantCell e (headerCell e.valid s.regs.rdi 1312 (by decide) (by decide))).1
  have gs := (grantCell e (streamCell e.valid v s.regs.rdi 104 (by decide) (by decide))).1
  have gl := (grantCell e (headerCell e.valid s.regs.rdi 720 (by decide) (by decide))).1
  have tb := e.fields.table v
  have qu := e.fields.queued v
  have lim := e.fields.limit v
  have can : canonical (b+139#64) = true := e.c139
  have addr := streamAddr q s
  have addr2 : word q.table + (q.outbound * 368#64 + (s.regs.rdi+104#64)) =
      stream s.regs.rdi q + 104#64 := by rw [←BitVec.add_assoc _ s.regs.rdi,←BitVec.add_assoc,addr]
  simp [read,slot,word,HeapFree.word,BitVec.add_assoc] at gt gs gl tb qu lim addr addr2 ip sp
  have all : Located b t path ∧ trace t path = sizePhase b s q ∧
      (∀ o ∈ sizePhase b s q, permits r o) ∧
      Probe s (roll t path) (if q.limit < q.queued then b+139 else b+83) ∧ Selected s (roll t path) q := by
    by_cases test : q.limit.toNat < q.queued.toNat <;>
    simp [path,sizePhase,trace,Located,roll,effect,plus,store,load,shiftRight,branch,cmp,zero,
      ShellSize.X86_64.multiplied,permits,observationAt,instructions,sites,offsets,Kept,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,read,write,e.codeImage,e.entry,e.live,
      e.c139,e.c112,e.c116,e.canonicalNext,over,PeerEvict.X86_64.zeroCompare,
      HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,
      slot,record,word,HeapFree.word,chunk,BitVec.add_assoc,Probe,Selected,gt,gs,gl,tb,qu,lim,can,idSlot,addr,addr2,ip,live,mem,sp,pt,ar,test,BitVec.lt_def]
      <;> exact regs
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.GSPush.X86_64
