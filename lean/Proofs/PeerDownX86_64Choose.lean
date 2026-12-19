import Proofs.PeerDownX86_64Clean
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
set_option maxHeartbeats 900000


theorem disabled (e : Boundary rights c s) (h : At c s t (c.base+220))
    (state : ptr t = c.a.state) (req : arg t = c.a.request) (peer : t.regs.rdx = c.a.peer)
    (old : Original c.a (peek t.mem)) (off : c.a.q.departure.scoring = 0) :
    ∃ u, Segment rights c.base t (disabledEvents c) u ∧ At c s u (c.base+289) ∧
      u.mem = t.mem ∧ u.mxcsr = t.mxcsr ∧ ptr u = c.a.state ∧ arg u = c.a.request ∧ u.regs.rdx = c.a.peer := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have g42_0 := (e.reads (c.a.state+920) (.inr (.inl (.inr (.inr (.inl rfl))))))
  have g43_0 := (e.reads (c.a.state+984) (.inr (.inl (.inr (.inr (.inr (.inl rfl)))))))
  have canonicalAt := e.target 289 (by decide)
  have sc := old.scoring
  have rt := old.retention
  simp [word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret] at ip sp live img state req peer sc rt off g42_0 g43_0 canonicalAt
  let path : List (Fin 69) := [42, 43, 44, 45]
  have run : Located c.base t path ∧ trace t path = disabledEvents c ∧ (∀ o ∈ disabledEvents c, permits rights o) := by
    simp [path,trace,Located,roll,disabledEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,state,req,peer,sc,rt,off,g42_0,g43_0,canonicalAt]
  let u := roll t path
  have memory : u.mem = t.mem := by
    simp [u,path,trace,Located,roll,disabledEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,state,req,peer,sc,rt,off,g42_0,g43_0,canonicalAt]
  have stable : Stable c.owned s.mem u.mem := memory.symm ▸ h.stable
  have held : Held c s u := by
    apply move h.toHeld _ stable
    all_goals simp [u,path,trace,Located,roll,disabledEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,state,req,peer,sc,rt,off,g42_0,g43_0,canonicalAt]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨held,?_,?_⟩,memory,?_⟩
  all_goals simp [u,path,trace,Located,roll,disabledEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,state,req,peer,sc,rt,off,g42_0,g43_0,canonicalAt]

theorem expired (e : Boundary rights c s) (h : At c s t (c.base+220))
    (state : ptr t = c.a.state) (req : arg t = c.a.request) (peer : t.regs.rdx = c.a.peer)
    (old : Original c.a (peek t.mem)) (on : c.a.q.departure.scoring ≠ 0) (off : c.a.q.retention = 0) :
    ∃ u, Segment rights c.base t (expiredEvents c) u ∧ At c s u (c.base+289) ∧
      u.mem = t.mem ∧ u.mxcsr = t.mxcsr ∧ ptr u = c.a.state ∧ arg u = c.a.request ∧ u.regs.rdx = c.a.peer := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have g42_0 := (e.reads (c.a.state+920) (.inr (.inl (.inr (.inr (.inl rfl))))))
  have g43_0 := (e.reads (c.a.state+984) (.inr (.inl (.inr (.inr (.inr (.inl rfl)))))))
  have canonicalAt := e.target 289 (by decide)
  have sc := old.scoring
  have rt := old.retention
  simp [word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret] at ip sp live img state req peer sc rt on off g42_0 g43_0 canonicalAt
  let path : List (Fin 69) := [42, 43, 44, 45, 46, 47]
  have run : Located c.base t path ∧ trace t path = expiredEvents c ∧ (∀ o ∈ expiredEvents c, permits rights o) := by
    simp [path,trace,Located,roll,expiredEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,state,req,peer,sc,rt,on,off,g42_0,g43_0,canonicalAt]
  let u := roll t path
  have memory : u.mem = t.mem := by
    simp [u,path,trace,Located,roll,expiredEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,state,req,peer,sc,rt,on,off,g42_0,g43_0,canonicalAt]
  have stable : Stable c.owned s.mem u.mem := memory.symm ▸ h.stable
  have held : Held c s u := by
    apply move h.toHeld _ stable
    all_goals simp [u,path,trace,Located,roll,expiredEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,state,req,peer,sc,rt,on,off,g42_0,g43_0,canonicalAt]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨held,?_,?_⟩,memory,?_⟩
  all_goals simp [u,path,trace,Located,roll,expiredEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,state,req,peer,sc,rt,on,off,g42_0,g43_0,canonicalAt]

theorem preserve (e : Boundary rights c s) (h : At c s t (c.base+220))
    (state : ptr t = c.a.state) (req : arg t = c.a.request) (peer : t.regs.rdx = c.a.peer)
    (old : Original c.a (peek t.mem)) (on : c.a.q.departure.scoring ≠ 0) (keep : c.a.q.retention ≠ 0) :
    ∃ u, Segment rights c.base t (preserveEvents c) u ∧ At c s u (c.base+244) ∧
      u.mem = t.mem ∧ u.mxcsr = t.mxcsr ∧ arg u = c.a.request ∧ u.regs.rdx = c.a.peer ∧ u.regs.rcx = c.a.q.retention := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have g42_0 := (e.reads (c.a.state+920) (.inr (.inl (.inr (.inr (.inl rfl))))))
  have g43_0 := (e.reads (c.a.state+984) (.inr (.inl (.inr (.inr (.inr (.inl rfl)))))))
  have canonicalAt := e.target 289 (by decide)
  have sc := old.scoring
  have rt := old.retention
  simp [word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret] at ip sp live img state req peer sc rt on keep g42_0 g43_0 canonicalAt
  let path : List (Fin 69) := [42, 43, 44, 45, 46, 47]
  have run : Located c.base t path ∧ trace t path = preserveEvents c ∧ (∀ o ∈ preserveEvents c, permits rights o) := by
    simp [path,trace,Located,roll,preserveEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,state,req,peer,sc,rt,on,keep,g42_0,g43_0,canonicalAt]
  let u := roll t path
  have memory : u.mem = t.mem := by
    simp [u,path,trace,Located,roll,preserveEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,state,req,peer,sc,rt,on,keep,g42_0,g43_0,canonicalAt]
  have stable : Stable c.owned s.mem u.mem := memory.symm ▸ h.stable
  have held : Held c s u := by
    apply move h.toHeld _ stable
    all_goals simp [u,path,trace,Located,roll,preserveEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,state,req,peer,sc,rt,on,keep,g42_0,g43_0,canonicalAt]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨held,?_,?_⟩,memory,?_⟩
  all_goals simp [u,path,trace,Located,roll,preserveEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,state,req,peer,sc,rt,on,keep,g42_0,g43_0,canonicalAt]

end Libp2p.PeerDown.X86_64
