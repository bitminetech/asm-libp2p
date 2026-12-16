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


theorem counted (e : Boundary r b s q) (h : AtPC s t (b+23) m)
    (st : Saved s q m) {v : Word} (num : read m s.regs.rcx = v) :
    ∃ u, Segment r b t (inspectCount b s) u ∧ AtPC s u (if v = 0 then b+112 else b+50) m ∧ Params s u ∧ u.regs.rax = v := by
  obtain ⟨ip,live,regs,stk,mem⟩ := h
  have im := loaded e (full st)
  have p0 := pop0 e st
  have r0 := (e.stack 8 (by decide)).1
  have p1 := pop1 e st
  have r1 := (e.stack 16 (by decide)).1
  have p2 := pop2 e st
  have r2 := (e.stack 24 (by decide)).1
  have p3 := pop3 e st
  have r3 := (e.stack 32 (by decide)).1
  have rr := e.usedRead
  have can := e.branch 112 (by decide)
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept] at ip live stk mem regs im p0 p1 p2 p3 r0 r1 r2 r3 rr num can
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 33) := [5, 6, 7, 8, 9, 10, 11]
  have all : Located b t path ∧ trace t path = inspectCount b s ∧
      (∀ o ∈ inspectCount b s, permits r o) ∧ AtPC s (roll t path) (if v = 0 then b+112 else b+50) m ∧ Params s (roll t path) ∧ (roll t path).regs.rax = v := by
    by_cases cfg : v = 0#64 <;> simp [path,trace,Located,roll,effect,regular,jump89,plus,store,load,shiftRight,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,
      HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,mem,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,im,AtPC,Params,
      inspectCount,p0,p1,p2,p3,r0,r1,r2,r3,rr,num,can,cfg]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.SeenExpire.X86_64
