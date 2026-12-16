import Proofs.ScoreRejectedX86_64Memory
namespace Libp2p.ScoreRejected.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Delivery} {xs : List Delivery}

theorem restore (e : Boundary r b s q) (h : AtPC s t (b+33) (m))
    (zeroReg : t.regs.rdx = 0) (closed : Saved s q m) :
    ∃ u, Segment r b t (epilogue b s) u ∧ Preserved s u ∧ u.regs.rax = 0 ∧ u.mem = m ∧ u.mxcsr = t.mxcsr := by
  obtain ⟨ip,live,regs,stk,mem⟩ := h
  have st : Stable (owned s q) s.mem m := full closed
  have readRet := st.read (p := s.regs.rsp) (fun _ j z => (e.separate _ z).2.2.1 j)
  have done := e.branch 90 (by decide)
  have can := e.canonicalRet
  simp only [ret] at can
  have im := loaded e st
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,arg,slot,Kept] at ip live stk mem regs im readRet can done
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := regs
  let path : List (Fin 24) := [7,8,21,22,23]
  have all : Located b t path ∧ trace t path = epilogue b s ∧
      (∀ o ∈ epilogue b s, permits r o) ∧
      Preserved s (roll t path) ∧ (roll t path).regs.rax = 0 ∧ (roll t path).mem = m ∧ (roll t path).mxcsr = t.mxcsr := by
    simp [path,trace,Located,roll,effect,regular,jump57,plus,store,load,shiftRight,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,
      HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,arg,slot,
      ip,live,stk,mem,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,im,readRet,can,Preserved,epilogue,e.readReturn,Value.trunc,zeroReg,done]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩


end Libp2p.ScoreRejected.X86_64
