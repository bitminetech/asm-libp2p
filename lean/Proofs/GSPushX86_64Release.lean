import Proofs.GSPushX86_64Gates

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



theorem release (e : Boundary r b s q) (h : Probe s t (b+139)) :
    ∃ u, Segment r b t (releasePhase b s) u ∧ Args b s u := by
  let path : List (Fin 41) := [37,38]
  obtain ⟨ip,live,mem,regs,sp,pt,ar⟩ := h
  have st : Stable (owned s q) s.mem s.mem := fun _ _ => rfl
  have im := loaded e (st.word (p:=s.regs.rsi+8) (v:=0) (fun _ h => .inr (.inr h)))
  have target := e.canonicalLeaf
  have gw := e.peerWrite
  have stack := (e.stack _ (.inl rfl)).2
  simp [slot,frame,BitVec.sub_eq_add_neg] at im ip sp target gw stack
  have all : Located b t path ∧ trace t path = releasePhase b s ∧
      (∀ o ∈ releasePhase b s, permits r o) ∧
      (roll t path).rip = b-53008 ∧ (roll t path).ms = none ∧
      (roll t path).mem = saved b s ∧ Kept s (roll t path) ∧
      (roll t path).regs.rsp = frame s ∧ (roll t path).regs.rdi = s.regs.rdi ∧
      (roll t path).regs.rsi = s.regs.rsi := by
    simp [path,releasePhase,callEffect,declined,saved,frame,BitVec.sub_eq_add_neg,
      trace,Located,roll,effect,plus,store,load,shiftRight,branch,cmp,zero,
      ShellSize.X86_64.multiplied,permits,observationAt,instructions,sites,offsets,Kept,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,read,write,e.codeImage,e.entry,e.live,
      e.c139,e.c112,e.c116,e.canonicalNext,over,PeerEvict.X86_64.zeroCompare,
      HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,
      slot,record,word,HeapFree.word,chunk,BitVec.add_assoc,im,ip,live,mem,sp,pt,ar,target,gw,stack]
    exact regs
  obtain ⟨l,tr,ok,ip,live,mem,regs,sp,pt,ar⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),⟨ip,live,mem,regs,sp,pt,ar⟩⟩

end Libp2p.GSPush.X86_64
