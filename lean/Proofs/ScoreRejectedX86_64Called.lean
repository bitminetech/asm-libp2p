import Proofs.ScoreRejectedX86_64Read
namespace Libp2p.ScoreRejected.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Delivery} {xs : List Delivery}


theorem called (e : Boundary r b s q) (h : AtPC s t (b+33) m)
    (st : Saved s q m) {a : Word}
    (pos : t.regs.rsi = a) (cnt : t.regs.rdx = word (xs.length+1))
    (nz : word (xs.length+1) ≠ 0)
    (val : half m a = word x.peer) (rd : r.read a 2) (small : x.peer < 2^16) :
    ∃ u, Segment r b t (invoke b s a) u ∧
      u.rip = b+2880 ∧ u.ms = none ∧ Kept s u ∧ u.regs.rsp = frame s ∧
      u.mem = save b s (prepare write (arg s) a x xs m) ∧
      u.regs.rdi = s.regs.rdi ∧ u.regs.rsi = arg s ∧ u.mxcsr = t.mxcsr := by
  obtain ⟨ip,live,regs,stk,mem⟩ := h
  have d1 := packed st 0 (a+2) (by decide)
  have d2 := packed d1 8 (word xs.length) (by decide)
  have d3 := adjusted st a x xs
  have g0 := (e.stack 0 (by decide)).2
  have g1 := (e.stack 16 (by decide)).2
  have g2 := (e.stack 24 (by decide)).2
  have g3 := (e.stack 32 (by decide)).2
  have g4 := (e.stack 8 (by decide)).1
  have im := loaded e (full st)
  have im1 := loaded e (full d1)
  have im2 := loaded e (full d2)
  have im3 := loaded e (full d3)
  have state := pop0 e d3
  have can := e.canonicalBody
  have dec : word (xs.length+1) - 1 = word xs.length := by
    simp [word,BitVec.ofNat_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  unfold half at val
  have mask : word x.peer &&& 0xffffffff#64 = word x.peer := by
    have ht : (word x.peer).toNat < 2^16 := by rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; exact small
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change (word x.peer).toNat &&& (2^32-1) = (word x.peer).toNat
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,arg,slot,Kept,prepare,save] at ip live stk mem regs pos cnt nz val rd dec mask im im1 im2 im3 g0 g1 g2 g3 g4 state can
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := regs
  let path : List (Fin 24) := [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
  have all : Located b t path ∧ trace t path = invoke b s a ∧
      (∀ o ∈ invoke b s a, permits r o) ∧
      (roll t path).rip = b+2880 ∧ (roll t path).ms = none ∧ Kept s (roll t path) ∧ (roll t path).regs.rsp = frame s ∧ (roll t path).mem = save b s (prepare write (arg s) a x xs m) ∧ (roll t path).regs.rdi = s.regs.rdi ∧ (roll t path).regs.rsi = arg s ∧ (roll t path).mxcsr = t.mxcsr := by
    simp [path,trace,Located,roll,effect,regular,jump57,plus,store,load,shiftRight,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,
      HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,arg,slot,
      ip,live,stk,mem,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,AtPC,pos,cnt,nz,val,rd,dec,mask,im,im1,im2,im3,g0,g1,g2,g3,g4,state,can,invoke,prepare,save,callEffect,Value.trunc,Size.mask,wordMask]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.ScoreRejected.X86_64
