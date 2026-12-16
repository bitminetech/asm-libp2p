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


theorem deliver (e : Boundary r b s q) (h : AtPC s t (b+174) m)
    (st : Saved s q m) {v : Word} (val : read m (frame s+8) = v) (branchVal : v = s.regs.rdi) :
    ∃ u, Segment r b t (dispatch b s) u ∧ u.rip = b-3712 ∧ u.ms = none ∧ Kept s u ∧ u.regs.rsp = frame s ∧ u.mem = save b s m ∧ u.regs.rdi = s.regs.rdi ∧ u.regs.rsi = arg s := by
  obtain ⟨ip,live,regs,stk,mem⟩ := h
  have g1 := (e.stack 8 (by decide)).1
  have g2 := (e.stack 0 (by decide)).2
  have im := loaded e st.stable
  have can := e.canonicalBody
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,arg,slot,Kept,prepare,save] at ip live stk mem regs val branchVal im g1 g2 can
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 53) := [43,44,45]
  have all : Located b t path ∧ trace t path = dispatch b s ∧
      (∀ o ∈ dispatch b s, permits r o) ∧
      (roll t path).rip = b-3712 ∧ (roll t path).ms = none ∧ Kept s (roll t path) ∧ (roll t path).regs.rsp = frame s ∧ (roll t path).mem = save b s m ∧ (roll t path).regs.rdi = s.regs.rdi ∧ (roll t path).regs.rsi = arg s := by
    simp [path,trace,Located,roll,effect,regular,jump137,plus,store,load,shiftRight,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,
      HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,arg,slot,
      ip,live,stk,mem,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,AtPC,im,g1,g2,val,branchVal,beq_eq_false_iff_ne,can,save,callEffect,Value.trunc,Size.mask,wordMask,dispatch]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem offer (e : Boundary r b s q) (h : AtPC s t (b+49) m)
    (st : Saved s q m) (branchVal : t.regs.rdi = s.regs.rdi) :
    ∃ u, Segment r b t (extensionTrace b s) u ∧ u.rip = b+44000 ∧ u.ms = none ∧ Kept s u ∧ u.regs.rsp = frame s ∧ u.mem = saveExt b s m ∧ u.regs.rdi = s.regs.rdi ∧ u.regs.rsi = arg s := by
  obtain ⟨ip,live,regs,stk,mem⟩ := h
  have g2 := (e.stack 0 (by decide)).2
  have im := loaded e st.stable
  have can := e.canonicalProbe
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,arg,slot,Kept,prepare,save] at ip live stk mem regs branchVal im g2 can
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 53) := [13,14]
  have all : Located b t path ∧ trace t path = extensionTrace b s ∧
      (∀ o ∈ extensionTrace b s, permits r o) ∧
      (roll t path).rip = b+44000 ∧ (roll t path).ms = none ∧ Kept s (roll t path) ∧ (roll t path).regs.rsp = frame s ∧ (roll t path).mem = saveExt b s m ∧ (roll t path).regs.rdi = s.regs.rdi ∧ (roll t path).regs.rsi = arg s := by
    simp [path,trace,Located,roll,effect,regular,jump137,plus,store,load,shiftRight,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,
      HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,arg,slot,
      ip,live,stk,mem,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,AtPC,im,g2,branchVal,beq_eq_false_iff_ne,can,saveExt,callEffect,Value.trunc,Size.mask,wordMask,extensionTrace]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.GossipOutReady.X86_64
