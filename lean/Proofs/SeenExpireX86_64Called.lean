import Proofs.SeenExpireX86_64Read
import Proofs.PeerEvictX86_64Visit
namespace Libp2p.SeenExpire.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Row} {xs : List Row}


theorem called (e : Boundary r b s q) (h : AtPC s t (b+101) m)
    (st : Saved s q m) (args : Params s t)
    (old : t.regs.r8 = word x.del.target.index) :
    ∃ u, Segment r b t (invoke b s) u ∧ u.rip = b+48672 ∧ u.ms = none ∧ Kept s u ∧ u.regs.rsp = frame s ∧ u.mem = save b s (prepare write s.regs.rsi x m) ∧ Params s u := by
  obtain ⟨ip,live,regs,stk,mem⟩ := h
  have im := loaded e (full st)
  obtain ⟨idx,key,tab,cnt⟩ := args
  have grant0 := e.targetWrite
  have grant1 := (e.stack 0 (by decide)).2
  have can := e.canonicalBody
  have im1 := loaded e (full (adjusted st x))
  unfold prepare at im1
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept] at ip live stk mem regs im idx key tab cnt old grant0 grant1 can im1
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 33) := [27, 28]
  have all : Located b t path ∧ trace t path = invoke b s ∧
      (∀ o ∈ invoke b s, permits r o) ∧ (roll t path).rip = b+48672 ∧ (roll t path).ms = none ∧ Kept s (roll t path) ∧ (roll t path).regs.rsp = frame s ∧ (roll t path).mem = save b s (prepare write s.regs.rsi x m) ∧ Params s (roll t path) := by
    simp [path,trace,Located,roll,effect,regular,jump89,plus,store,load,shiftRight,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,
      HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,mem,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,im,AtPC,Params,
      invoke,idx,key,tab,cnt,old,grant0,grant1,can,im1,prepare,save,callEffect]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.SeenExpire.X86_64
