import Proofs.GossipOutReadyX86_64Memory
namespace Libp2p.GossipOutReady.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Entry} {xs : List Entry}


theorem again (e : Boundary r b s q) (h : AtPC s t (b+188) m)
    (st : Saved s q m) {a count : Word}
    (pos : read m (frame s+24) = a) (cnt : read m (frame s+32) = count) :
    ∃ u, Segment r b t (resumeTrace b s) u ∧ AtPC s u (b+71) m ∧
      u.regs.rdx = a ∧ u.regs.r8 = count ∧ u.regs.rsi = s.regs.rsi := by
  obtain ⟨ip,live,regs,stk,mem⟩ := h
  have g1 := (e.stack 16 (by decide)).1
  have g2 := (e.stack 24 (by decide)).1
  have g3 := (e.stack 32 (by decide)).1
  have req := st.request
  have im := loaded e (st.stable)
  have can := e.branch 71 (by decide)
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,arg,slot,Kept,prepare,save] at ip live stk mem regs pos cnt im req g1 g2 g3 can
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 53) := [46,47,48,49]
  have all : Located b t path ∧ trace t path = resumeTrace b s ∧
      (∀ o ∈ resumeTrace b s, permits r o) ∧
      AtPC s (roll t path) (b+71) m ∧ (roll t path).regs.rdx = a ∧ (roll t path).regs.r8 = count ∧ (roll t path).regs.rsi = s.regs.rsi := by
    simp [path,trace,Located,roll,effect,regular,jump137,plus,store,load,shiftRight,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,
      HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,arg,slot,
      ip,live,stk,mem,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,AtPC,pos,cnt,im,req,g1,g2,g3,can,resumeTrace]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.GossipOutReady.X86_64
