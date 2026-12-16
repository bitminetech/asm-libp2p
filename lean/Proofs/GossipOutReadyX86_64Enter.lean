import Proofs.GossipOutReadyX86_64Flags
namespace Libp2p.GossipOutReady.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Entry} {xs : List Entry}

theorem enterLoop (e : Boundary r b s q) (h : AtPC s t (b+59) m)
    (st : Saved s q m) :
    ∃ u, Segment r b t (enter b s) u ∧ AtPC s u (b+71) m ∧
      u.regs.rdx = q.start ∧ u.regs.r8 = word q.rows.length ∧ u.regs.rsi = s.regs.rsi := by
  obtain ⟨ip,live,regs,stk,mem⟩ := h
  have first := readRequest e st.stable 0 (by decide)
  simp [word,peek] at first
  have pos := first.trans e.header.1
  have cnt := (readRequest e st.stable 8 (by decide)).trans e.header.2.1
  have g1 := e.requestRead 0 (by decide)
  have g2 := e.requestRead 8 (by decide)
  have g3 := (e.stack 16 (by decide)).1
  have req := st.request
  have im := loaded e (st.stable)
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,arg,slot,Kept,prepare,save] at ip live stk mem regs pos cnt im req g1 g2 g3
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 53) := [15,16,17]
  have all : Located b t path ∧ trace t path = enter b s ∧
      (∀ o ∈ enter b s, permits r o) ∧
      AtPC s (roll t path) (b+71) m ∧ (roll t path).regs.rdx = q.start ∧ (roll t path).regs.r8 = word q.rows.length ∧ (roll t path).regs.rsi = s.regs.rsi := by
    simp [path,trace,Located,roll,effect,regular,jump137,plus,store,load,shiftRight,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,
      HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,arg,slot,
      ip,live,stk,mem,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,AtPC,pos,cnt,im,req,g1,g2,g3,enter]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩


end Libp2p.GossipOutReady.X86_64
