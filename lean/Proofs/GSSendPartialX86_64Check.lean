import Models.GSSendPartialX86_64Run
import Proofs.GSSendPartialX86_64Read
namespace Libp2p.GSSendPartial.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




def Ready (s t : Cpu) (loc : Word) (m : Mem) (q : Request) :=
  AtPC s t loc m ∧ t.regs.rsi = s.regs.rsi ∧ t.regs.rdx = place q

theorem check (e : Boundary r b s q) (z : Reserved b s q)
    (h : AtPC s t (b+85) (allocated b s q)) :
    ∃ u, Segment r b t (checkPhase b s) u ∧ Ready s u (if place q = 0 then b+235 else b+103) (allocated b s q) q := by
  obtain ⟨ip,live,regs,stk,mem⟩ := h
  have st := z.full
  have im := fullImage e st
  have slotValue := (pointers e z).2
  have reqValue := z.placeRead
  have rr := (e.request 8 (by decide) (by decide)).1
  have g0 := (e.stack _ (.inr (.inr rfl))).1
  have g1 := rr
  have sp := e.exitPC
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept] at ip live stk mem regs im slotValue reqValue g0 g1 sp
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 66) := [22, 23, 24, 25]
  have all : Located b t path ∧ trace t path = checkPhase b s ∧
      (∀ o ∈ checkPhase b s, permits r o) ∧
      Ready s (roll t path) (if place q = 0 then b+235 else b+103) (allocated b s q) q := by
    by_cases cfg : place q = 0#64 <;> simp [cfg,path,trace,Located,roll,effect,regular,jump26,jump30,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,mem,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,im,slotValue,reqValue,g0,g1,sp,AtPC,Ready,checkPhase]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.GSSendPartial.X86_64
