import Proofs.GSSendPartialX86_64Body
namespace Libp2p.GSSendPartial.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




theorem finish (e : Boundary r b s q) (h : AtPC s t (b+235) (result b s q))
    (closed : Closed s q (result b s q)) :
    ∃ u, Segment r b t (exitPhase b s) u ∧ Preserved s u ∧ u.regs.rax = 0 ∧ u.mem = result b s q := by
  obtain ⟨ip,live,regs,stk,mem⟩ := h
  have st : Stable (footprint s q) s.mem (result b s q) := closed
  have readRet := st.read (p := s.regs.rsp) (fun _ j z => (e.separate _ z).2.2.2.2.2.1 j)
  have can := e.canonicalRet
  simp only [ret] at can
  have im := fullImage e st
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept] at ip live stk mem regs im readRet can
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 66) := [63, 64, 65]
  have all : Located b t path ∧ trace t path = exitPhase b s ∧
      (∀ o ∈ exitPhase b s, permits r o) ∧
      Preserved s (roll t path) ∧ (roll t path).regs.rax = 0 ∧ (roll t path).mem = result b s q := by
    simp [path,trace,Located,roll,effect,regular,jump26,jump30,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,mem,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,im,readRet,can,Preserved,exitPhase,e.readReturn,Value.trunc]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.GSSendPartial.X86_64
