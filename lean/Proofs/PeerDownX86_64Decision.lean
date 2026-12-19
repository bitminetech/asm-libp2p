import Proofs.PeerDownX86_64Action
namespace Libp2p.PeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable)
open MeshRemove.X86_64 (thenWrite widen unchanged)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000


theorem accepted (e : Boundary rights c s) (h : At c s t (c.base+66))
    (status : t.regs.rax = 0) :
    ∃ u, Segment rights c.base t (acceptedEvents c) u ∧ At c s u (c.base+71) ∧
      u.mem = t.mem ∧ u.mxcsr = t.mxcsr := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have canonicalAt := e.target 181 (by decide)
  simp [word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret] at ip sp live img status canonicalAt
  let path : List (Fin 69) := [13, 14]
  have run : Located c.base t path ∧ trace t path = acceptedEvents c ∧ (∀ o ∈ acceptedEvents c, permits rights o) := by
    simp [path,trace,Located,roll,acceptedEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,status,canonicalAt]
  let u := roll t path
  have memory : u.mem = t.mem := by
    simp [u,path,trace,Located,roll,acceptedEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,status,canonicalAt]
  have stable : Stable c.owned s.mem u.mem := memory.symm ▸ h.stable
  have held : Held c s u := by
    apply move h.toHeld _ stable
    all_goals simp [u,path,trace,Located,roll,acceptedEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,status,canonicalAt]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨held,?_,?_⟩,memory,?_⟩
  all_goals simp [u,path,trace,Located,roll,acceptedEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,status,canonicalAt]

theorem skipped (e : Boundary rights c s) (h : At c s t (c.base+66))
    (status : t.regs.rax = 1) :
    ∃ u, Segment rights c.base t (skippedEvents c) u ∧ At c s u (c.base+181) ∧
      u.mem = t.mem ∧ u.mxcsr = t.mxcsr := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have canonicalAt := e.target 181 (by decide)
  simp [word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret] at ip sp live img status canonicalAt
  let path : List (Fin 69) := [13, 14]
  have run : Located c.base t path ∧ trace t path = skippedEvents c ∧ (∀ o ∈ skippedEvents c, permits rights o) := by
    simp [path,trace,Located,roll,skippedEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,status,canonicalAt]
  let u := roll t path
  have memory : u.mem = t.mem := by
    simp [u,path,trace,Located,roll,skippedEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,status,canonicalAt]
  have stable : Stable c.owned s.mem u.mem := memory.symm ▸ h.stable
  have held : Held c s u := by
    apply move h.toHeld _ stable
    all_goals simp [u,path,trace,Located,roll,skippedEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,status,canonicalAt]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨held,?_,?_⟩,memory,?_⟩
  all_goals simp [u,path,trace,Located,roll,skippedEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,status,canonicalAt]

end Libp2p.PeerDown.X86_64
