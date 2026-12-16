import Proofs.McShiftX86_64Timed
import Proofs.PeerEvictX86_64Visit
namespace Libp2p.McShift.X86_64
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


def Packed (s t : Cpu) := t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = arg s

theorem called (e : Boundary r b s q) (h : AtPC s t (b+99) m)
    (st : Saved s q m) (args : Ready s t q.cfg x)
    (data : read m (s.regs.rdi+offset q.cfg x+48) = x.heap.offset)
    (rd : r.read (s.regs.rdi+offset q.cfg x+48) 8) :
    ∃ u, Segment r b t (invoke b s q.cfg x) u ∧ u.rip = b-48384 ∧ u.ms = none ∧ Kept s u ∧ u.regs.rsp = frame s ∧ u.mem = save b s (prepare write (arg s) q.cfg x m) ∧ Packed s u := by
  obtain ⟨ip,live,regs,stk,mem⟩ := h
  have im := loaded e (full st)
  obtain ⟨idx,old,cap,stride,off,row⟩ := args
  have dbl := twice q.cfg.capacity
  have can := e.canonicalBody
  have grant := (e.stack 0 (by decide)).2
  have st0 := st
  have g0 := (e.stack 16 (by decide)).2
  have st1 := packed st0 0 x.heap.offset (by decide)
  have im1 := loaded e (full st1)
  have g1 := (e.stack 24 (by decide)).2
  have st2 := packed st1 8 (word (2*q.cfg.capacity)) (by decide)
  have im2 := loaded e (full st2)
  have g2 := (e.stack 32 (by decide)).2
  have st3 := packed st2 16 (word x.del.target.index) (by decide)
  have im3 := loaded e (full st3)
  have g3 := (e.stack 40 (by decide)).2
  have st4 := packed st3 24 (word q.cfg.stride) (by decide)
  have im4 := loaded e (full st4)
  have g4 := (e.stack 48 (by decide)).2
  have st5 := packed st4 32 (offset q.cfg x) (by decide)
  have im5 := loaded e (full st5)
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,count,arg,slot,Kept] at ip live stk mem regs im idx old cap stride off row rd data dbl grant can g0 g1 g2 g3 g4 im1 im2 im3 im4 im5
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 35) := [22, 23, 24, 25, 26, 27, 28, 29, 30]
  have all : Located b t path ∧ trace t path = invoke b s q.cfg x ∧
      (∀ o ∈ invoke b s q.cfg x, permits r o) ∧ (roll t path).rip = b-48384 ∧ (roll t path).ms = none ∧ Kept s (roll t path) ∧ (roll t path).regs.rsp = frame s ∧ (roll t path).mem = save b s (prepare write (arg s) q.cfg x m) ∧ Packed s (roll t path) := by
    simp [path,trace,Located,roll,effect,regular,jump138,plus,store,load,shiftRight,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,
      HeapFree.X86_64.zeroTest,ShellSize.X86_64.trunc_quad,word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,count,arg,slot,
      ip,live,stk,mem,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,im,AtPC,Params,
      invoke,idx,old,cap,stride,off,row,rd,data,dbl,grant,can,g0,g1,g2,g3,g4,im1,im2,im3,im4,im5,Packed,prepare,save,callEffect]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.McShift.X86_64
