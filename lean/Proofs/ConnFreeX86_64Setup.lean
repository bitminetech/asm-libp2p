import Proofs.ConnFreeX86_64Memory

namespace Libp2p.ConnFree.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


structure Args (b : Val) (s t : Cpu) (q : Request) : Prop where
  pc : t.rip = b-26448
  live : t.ms = none
  memory : t.mem = saved b s q
  regs : Kept s t
  stack : t.regs.rsp = frame s
  state : t.regs.rdi = s.regs.rdi
  request : t.regs.rsi = slot s

def pre : List (Fin 14) := [0,1,2,3,4,5,6,7,8,9,10,11]

set_option maxHeartbeats 600000

theorem init (e : Boundary r b s q) : ∃ t, Segment r b s (before b s q) t ∧ Args b s t q := by
  have im := loadedBefore e (first s q)
  have im2 := loadedBefore e (second s q)
  have im3 := loaded e (third s q)
  have im4 := loaded e (countedOk s q)
  have count := liveRead e
  have sub := debitWord e.valid
  have target := e.canonicalLeaf
  have slotRead := e.fields.1
  have dataRead := e.fields.2.1
  have addr : word q.slot + (s.regs.rdi + 128#64) = s.regs.rdi + (word q.slot + 128#64) := by bv_omega
  have flagAddr : word q.slot + (s.regs.rdi + 4#64) = s.regs.rdi + (word q.slot + 4#64) := by bv_omega
  simp [marshalled,counted,debit,cleared,clear,write,read,zero32,record,slot,BitVec.add_assoc,BitVec.sub_eq_add_neg]
    at im im2 im3 im4 sub count target slotRead dataRead
  have loc : Located b s pre := by
    simp [pre,Located,offsets,effect,store,load,instructions,sites,Cpu.setReg,Regs.set,
      Cpu.setFlags,Cpu.setRip,Value.writeView,BitVec.add_assoc,e.entry,e.live,e.codeImage,
      BitVec.sub_eq_add_neg,im,im2,im3,im4,sub,count,heapDelta,slotRead,dataRead,addr,flagAddr,target]
  have recd : trace s pre = before b s q := by
    simp [pre,before,roll,trace,offsets,effect,store,load,observationAt,instructions,sites,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,frame,slot,record,
      BitVec.sub_eq_add_neg,BitVec.add_assoc,e.entry,slotRead,addr,flagAddr]
  have grants := e.grants _ (dataSlot e.valid)
  rw [dataAddr] at grants
  have cnt := e.grants _ (countSlot e.valid)
  have run := loc.run e.code (by
    rw [recd]; simp [before,permits]
    exact ⟨e.input,grants.1,grants.2,e.flag,cnt.1,cnt.2,(e.stack _ (.inr rfl)).2,(e.stack _ (.inl rfl)).2⟩)
  refine ⟨_,recd ▸ run,?_⟩
  constructor
  all_goals simp [pre,roll,offsets,effect,store,load,callEffect,Kept,heapDelta,
    Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,BitVec.add_assoc,e.entry,e.live,
    saved,marshalled,counted,debit,cleared,clear,zero32,write,record,frame,slot,BitVec.sub_eq_add_neg,
    count,sub,slotRead,dataRead,addr,flagAddr]

end Libp2p.ConnFree.X86_64
