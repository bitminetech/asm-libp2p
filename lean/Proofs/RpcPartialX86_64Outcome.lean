import Models.RpcPartialX86_64Events
import Proofs.RpcPartialX86_64Scratch

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem saveOutcome (e : Boundary rights c s)
    (h : At c s t (c.base+1001))
    (in6 : t.regs.r10 = x)
    (fit201 : c.a.editWord (c.a.retained)) :
    ∃ u, Segment rights c.base t (saveOutcomeEvents c) u ∧ At c s u (c.base+1009) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.retained) (x)) := by
  have image := loaded e h.frame
  have ok200 := (e.reads (c.frame+40) (.inl ⟨40,by decide,by decide,by decide,rfl⟩))
  have get200 : peek t.mem (c.frame+40) = c.a.retained := by
    rw [readView]
    exact h.saved.output
  have ok201 := (e.writes (c.a.retained) (.inr fit201))
  let m201 := poke t.mem (c.a.retained) (x)
  have fr201 : Same c s m201 := Same.writeAt e h.frame (.inr fit201) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m201] at image in6 ok200 get200 ok201
  let path : List (Fin 205) := [200, 201]
  have run : Located c.base t path ∧ trace t path = (saveOutcomeEvents c) ∧ (∀ o ∈ (saveOutcomeEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      saveOutcomeEvents,m201,
      h.ipAt,h.stack,h.live,image,in6,ok200,get200,ok201]
  let u := roll t path
  have raw : u.mem = m201 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      saveOutcomeEvents,m201,
      h.ipAt,h.stack,h.live,image,in6,ok200,get200,ok201]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.retained) (x)) := by
    rw [raw]
    simp only [m201,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.retained) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit201 y hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr201,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      saveOutcomeEvents,m201,
      h.ipAt,h.stack,h.live,image,in6,ok200,get200,ok201]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      saveOutcomeEvents,m201,
      h.ipAt,h.stack,h.live,image,in6,ok200,get200,ok201] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      saveOutcomeEvents,m201,
      h.ipAt,h.stack,h.live,image,in6,ok200,get200,ok201]


end Libp2p.RpcPartial.X86_64
