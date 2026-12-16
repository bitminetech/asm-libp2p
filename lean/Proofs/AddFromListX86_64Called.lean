import Proofs.AddFromListX86_64Memory
namespace Libp2p.AddFromList.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Entry} {xs : List Entry}


theorem called (e : Boundary r b s q) (h : AtPC s t (b+17) m)
    (st : Saved s q m) {a : Word}
    (key : t.regs.rsi = s.regs.rsi) (topic : x.topic = q.topic) (now : x.now = q.now)
    (pos : t.regs.rdx = a) (cnt : t.regs.r8 = word (xs.length+1))
    (nz : word (xs.length+1) ≠ 0)
    (val : m.readSize .d a = word x.peer) (rd : r.read a 4) (small : x.peer < 2^32) :
    ∃ u, Segment r b t (invoke b s a) u ∧
      u.rip = b-30048 ∧ u.ms = none ∧ Kept s u ∧ u.regs.rsp = frame s ∧
      u.mem = save b s (prepare write (frame s) a x xs m) ∧
      u.regs.rdi = s.regs.rdi ∧ u.regs.rsi = arg s := by
  obtain ⟨ip,live,regs,stk,mem⟩ := h

  have d1 := packed st.stable 24 (a+4) (by decide)
  have d2 := packed d1 32 (word xs.length) (by decide)
  have d3 := packed d2 48 (word x.peer) (by decide)
  have d4 := packed d3 56 (word x.topic) (by decide)
  have d5 := packed d4 64 x.now (by decide)
  have g0 := (e.stack 0 (by decide)).2
  have g1 := (e.stack 24 (by decide)).2
  have g2 := (e.stack 32 (by decide)).2
  have g3 := (e.stack 48 (by decide)).2
  have g4 := (e.stack 8 (by decide)).1
  have g5 := (e.stack 56 (by decide)).2
  have g6 := (e.stack 64 (by decide)).2
  have g7 := e.requestRead 0 (by decide)
  have g8 := e.requestRead 16 (by decide)
  have im := loaded e st.stable
  have im1 := loaded e d1
  have im2 := loaded e d2
  have im3 := loaded e d3
  have im4 := loaded e d4
  have im5 := loaded e d5
  have top := readRequest e d3 0 (by decide)
  have topic0 := e.header.1
  have time := (readRequest e d4 16 (by decide)).trans e.header.2.2
  have state := (savedPrepare st a x xs).1.state
  have can := e.canonicalBody
  have dec : word (xs.length+1) - 1 = word xs.length := by
    simp [word,BitVec.ofNat_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have mask : word x.peer &&& 0xffffffff#64 = word x.peer := by
    have ht : (word x.peer).toNat < 2^32 := by rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; exact small
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change (word x.peer).toNat &&& (2^32-1) = (word x.peer).toNat
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]
  simp [word,frame,prepared,topic,now,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,arg,slot,Kept,prepare,save] at ip live stk mem regs pos cnt nz val rd dec mask im im1 im2 im3 g0 g1 g2 g3 g4 g5 g6 g7 g8 im4 im5 top topic0 time state can key
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 26) := [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  have all : Located b t path ∧ trace t path = invoke b s a ∧
      (∀ o ∈ invoke b s a, permits r o) ∧
      (roll t path).rip = b-30048 ∧ (roll t path).ms = none ∧ Kept s (roll t path) ∧ (roll t path).regs.rsp = frame s ∧ (roll t path).mem = save b s (prepare write (frame s) a x xs m) ∧ (roll t path).regs.rdi = s.regs.rdi ∧ (roll t path).regs.rsi = arg s := by
    simp [path,trace,Located,roll,effect,regular,jump78,plus,store,load,shiftRight,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,
      HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,arg,slot,
      ip,live,stk,mem,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,AtPC,pos,cnt,nz,val,rd,dec,mask,im,im1,im2,im3,g0,g1,g2,g3,g4,g5,g6,g7,g8,im4,im5,top,topic0,time,state,can,key,topic,now,invoke,prepare,save,callEffect,Value.trunc,Size.mask,wordMask]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.AddFromList.X86_64
