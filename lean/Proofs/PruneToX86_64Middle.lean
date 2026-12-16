import Proofs.PruneToX86_64Convert
namespace Libp2p.PruneTo.X86_64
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

theorem prepareSend (e : Boundary r b s q)
    (h : AtPC s t (b+127) (slot s) (convert b s (seconds q) (joined s q))) :
    ∃ u, Segment r b t (middle b s) u ∧
      AtPC s u (b-7584) (frame s) (save b s (convert b s (seconds q) (joined s q))) ∧
      u.regs.rdi = s.regs.rdi ∧ u.regs.rsi = frame s+32 := by
  obtain ⟨ip,live,regs,stk,mem⟩ := h
  have im := loaded e (full (converted e))
  have state := (readSlot e (converted e) 8 (by decide) (by decide)).trans
    (readStored s.mem (slot s) s.regs.rdi)
  have rd := (e.stack 8 (by decide)).1
  have wr := (e.stack 0 (by decide)).2
  have dest := e.canonicalBody
  simp [word,slot,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,Kept] at ip live stk mem regs im state rd wr dest
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 32) := [27,28,29]
  have all : Located b t path ∧ trace t path = middle b s ∧
      (∀ o ∈ middle b s, permits r o) ∧
      AtPC s (roll t path) (b-7584) (frame s) (save b s (convert b s (seconds q) (joined s q))) ∧
      (roll t path).regs.rdi = s.regs.rdi ∧ (roll t path).regs.rsi = frame s+32 := by
    simp [path,trace,Located,roll,effect,plus,store,load,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,
      ShellSize.X86_64.trunc_quad,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,
      ip,live,stk,mem,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,im,state,rd,wr,save,AtPC,middle,callEffect,dest]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.PruneTo.X86_64
