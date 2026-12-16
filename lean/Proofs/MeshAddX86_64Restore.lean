import Proofs.MeshAddX86_64Memory
namespace Libp2p.MeshAdd.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




variable {m : Mem}
theorem restore (e : Boundary r b s q) (h : AtPC s t (b+122) (frame s+8) m)
    (zeroReg : t.regs.rax = 0) (closed : Stable (owned s q) s.mem m) :
    ∃ u, Segment r b t (epilogue b s) u ∧ Preserved s u ∧ u.regs.rax = 0 ∧ u.mem = m := by
  obtain ⟨ip,live,regs,stk,mem⟩ := h
  have st : Stable (owned s q) s.mem m := closed
  have readRet := st.read (p := s.regs.rsp) (fun _ j z => (e.separate _ z).2.1 j)
  have can := e.canonicalRet
  simp only [ret] at can
  have im := loaded e st
  simp [word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,Kept] at ip live stk mem regs im readRet can
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 28) := [26,27]
  have all : Located b t path ∧ trace t path = epilogue b s ∧
      (∀ o ∈ epilogue b s, permits r o) ∧
      Preserved s (roll t path) ∧ (roll t path).regs.rax = 0 ∧ (roll t path).mem = m := by
    simp [path,trace,Located,roll,effect,plus,store,load,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,
      ShellSize.X86_64.trunc_quad,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,
      ip,live,stk,mem,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,im,readRet,can,Preserved,epilogue,e.readReturn,Value.trunc,zeroReg]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩



end Libp2p.MeshAdd.X86_64
