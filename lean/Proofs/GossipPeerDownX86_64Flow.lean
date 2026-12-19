import Proofs.CandidatesX86_64Flow
import Proofs.GossipPeerDownX86_64Promise
namespace Libp2p.GossipPeerDown.X86_64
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

variable {cell topic count : Word} {row : Row}

theorem rebase (h : Held c s t) (live : u.ms = none)
    (mem : u.mem = t.mem)
    (regs : ScoreMeshLeave.X86_64.saved u = ScoreMeshLeave.X86_64.saved t) :
    Held c s u := ⟨live,mem.symm ▸ h.stable,regs.trans h.saved⟩

theorem empty (e : Boundary rights c s)
    (h : At c s t (c.base+63))
    (slots : Slots c s t.mem cell topic count) (test : count = 0#64) :
    ∃ u, Segment rights c.base t (testCount c) u ∧ At c s u (c.base+251) ∧
      u.mem = t.mem ∧ u.mxcsr = t.mxcsr := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have canon := e.target 251 (by decide)
  have left := slots.left
  have g14_0 := (e.reads (c.frame+24) (.inl (.inr (.inr (.inl rfl)))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret] at ip sp live img left test canon g14_0
  let path : List (Fin 61) := [14, 15, 16]
  have run : Located c.base t path ∧ trace t path = testCount c ∧ (∀ o ∈ testCount c, permits rights o) := by
    simp [path,trace,Located,roll,testCount,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,left,test,canon,g14_0]
  let u := roll t path
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · apply rebase h.toHeld
      all_goals simp [u,path,trace,Located,roll,testCount,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,left,test,canon,g14_0]
    all_goals simp [u,path,trace,Located,roll,testCount,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,left,test,canon,g14_0]
  · simp [u,path,trace,Located,roll,testCount,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,left,test,canon,g14_0]

theorem more (e : Boundary rights c s)
    (h : At c s t (c.base+63))
    (slots : Slots c s t.mem cell topic count) (test : count ≠ 0#64) :
    ∃ u, Segment rights c.base t (testCount c) u ∧ At c s u (c.base+77) ∧
      u.mem = t.mem ∧ u.mxcsr = t.mxcsr := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have canon := e.target 251 (by decide)
  have left := slots.left
  have g14_0 := (e.reads (c.frame+24) (.inl (.inr (.inr (.inl rfl)))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret] at ip sp live img left test canon g14_0
  let path : List (Fin 61) := [14, 15, 16]
  have run : Located c.base t path ∧ trace t path = testCount c ∧ (∀ o ∈ testCount c, permits rights o) := by
    simp [path,trace,Located,roll,testCount,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,left,test,canon,g14_0]
  let u := roll t path
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · apply rebase h.toHeld
      all_goals simp [u,path,trace,Located,roll,testCount,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,left,test,canon,g14_0]
    all_goals simp [u,path,trace,Located,roll,testCount,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,left,test,canon,g14_0]
  · simp [u,path,trace,Located,roll,testCount,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,left,test,canon,g14_0]

theorem unused (e : Boundary rights c s)
    (h : At c s t (c.base+77))
    (slots : Slots c s t.mem cell topic count)
    (occ : c.a.atRow cell topic row) (inputs : Fields c.a (peek t.mem) cell topic row) (test : row.leave.departure.used = 0#64) :
    ∃ u, Segment rights c.base t (testUsed c topic) u ∧ At c s u (c.base+211) ∧
      u.mem = t.mem ∧ u.mxcsr = t.mxcsr ∧ ptr u = cell ∧ arg u = topic := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have canon := e.target 211 (by decide)
  have cellAt := slots.cellAt
  have topicAt := slots.topicAt
  have field := inputs.mesh.fields.used
  have g17_0 := (e.reads (c.frame+32) (.inl (.inr (.inr (.inr (.inl rfl))))))
  have g18_0 := (e.reads (c.frame+40) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have g19_0 := (e.reads (topic) (.inr (.inl (Args.containsRow occ (by simp [rowWord,topicWord,cellWord])))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret] at ip sp live img cellAt topicAt field test canon g17_0 g18_0 g19_0
  let path : List (Fin 61) := [17, 18, 19, 20, 21]
  have run : Located c.base t path ∧ trace t path = testUsed c topic ∧ (∀ o ∈ testUsed c topic, permits rights o) := by
    simp [path,trace,Located,roll,testUsed,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,field,test,canon,g17_0,g18_0,g19_0]
  let u := roll t path
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · apply rebase h.toHeld
      all_goals simp [u,path,trace,Located,roll,testUsed,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,field,test,canon,g17_0,g18_0,g19_0]
    all_goals simp [u,path,trace,Located,roll,testUsed,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,field,test,canon,g17_0,g18_0,g19_0]
  · simp [u,path,trace,Located,roll,testUsed,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,field,test,canon,g17_0,g18_0,g19_0]

theorem occupied (e : Boundary rights c s)
    (h : At c s t (c.base+77))
    (slots : Slots c s t.mem cell topic count)
    (occ : c.a.atRow cell topic row) (inputs : Fields c.a (peek t.mem) cell topic row) (test : row.leave.departure.used ≠ 0#64) :
    ∃ u, Segment rights c.base t (testUsed c topic) u ∧ At c s u (c.base+95) ∧
      u.mem = t.mem ∧ u.mxcsr = t.mxcsr ∧ ptr u = cell ∧ arg u = topic := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have canon := e.target 211 (by decide)
  have cellAt := slots.cellAt
  have topicAt := slots.topicAt
  have field := inputs.mesh.fields.used
  have g17_0 := (e.reads (c.frame+32) (.inl (.inr (.inr (.inr (.inl rfl))))))
  have g18_0 := (e.reads (c.frame+40) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have g19_0 := (e.reads (topic) (.inr (.inl (Args.containsRow occ (by simp [rowWord,topicWord,cellWord])))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret] at ip sp live img cellAt topicAt field test canon g17_0 g18_0 g19_0
  let path : List (Fin 61) := [17, 18, 19, 20, 21]
  have run : Located c.base t path ∧ trace t path = testUsed c topic ∧ (∀ o ∈ testUsed c topic, permits rights o) := by
    simp [path,trace,Located,roll,testUsed,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,field,test,canon,g17_0,g18_0,g19_0]
  let u := roll t path
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · apply rebase h.toHeld
      all_goals simp [u,path,trace,Located,roll,testUsed,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,field,test,canon,g17_0,g18_0,g19_0]
    all_goals simp [u,path,trace,Located,roll,testUsed,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,field,test,canon,g17_0,g18_0,g19_0]
  · simp [u,path,trace,Located,roll,testUsed,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,field,test,canon,g17_0,g18_0,g19_0]

theorem outsideMesh (e : Boundary rights c s)
    (h : At c s t (c.base+95))
    (occ : c.a.atRow cell topic row) (inputs : Fields c.a (peek t.mem) cell topic row)
    (cellAt : ptr t = cell) (topicAt : arg t = topic) (test : row.leave.departure.member &&& 2#64 = 0#64) :
    ∃ u, Segment rights c.base t (testJoined c cell) u ∧ At c s u (c.base+129) ∧
      u.mem = t.mem ∧ u.mxcsr = t.mxcsr ∧ ptr u = cell ∧ arg u = topic := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have canon := e.target 129 (by decide)
  have field := inputs.mesh.fields.member
  have g22_0 := (e.reads (cell) (.inr (.inl (Args.containsRow occ (by simp [rowWord,topicWord,cellWord])))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret] at ip sp live img field cellAt topicAt test canon g22_0
  let path : List (Fin 61) := [22, 23, 24]
  have run : Located c.base t path ∧ trace t path = testJoined c cell ∧ (∀ o ∈ testJoined c cell, permits rights o) := by
    simp [path,trace,Located,roll,testJoined,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,field,cellAt,topicAt,test,canon,g22_0]
  let u := roll t path
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · apply rebase h.toHeld
      all_goals simp [u,path,trace,Located,roll,testJoined,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,field,cellAt,topicAt,test,canon,g22_0]
    all_goals simp [u,path,trace,Located,roll,testJoined,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,field,cellAt,topicAt,test,canon,g22_0]
  · simp [u,path,trace,Located,roll,testJoined,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,field,cellAt,topicAt,test,canon,g22_0]

theorem insideMesh (e : Boundary rights c s)
    (h : At c s t (c.base+95))
    (occ : c.a.atRow cell topic row) (inputs : Fields c.a (peek t.mem) cell topic row)
    (cellAt : ptr t = cell) (topicAt : arg t = topic) (test : row.leave.departure.member &&& 2#64 ≠ 0#64) :
    ∃ u, Segment rights c.base t (testJoined c cell) u ∧ At c s u (c.base+104) ∧
      u.mem = t.mem ∧ u.mxcsr = t.mxcsr ∧ ptr u = cell ∧ arg u = topic := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have canon := e.target 129 (by decide)
  have field := inputs.mesh.fields.member
  have g22_0 := (e.reads (cell) (.inr (.inl (Args.containsRow occ (by simp [rowWord,topicWord,cellWord])))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret] at ip sp live img field cellAt topicAt test canon g22_0
  let path : List (Fin 61) := [22, 23, 24]
  have run : Located c.base t path ∧ trace t path = testJoined c cell ∧ (∀ o ∈ testJoined c cell, permits rights o) := by
    simp [path,trace,Located,roll,testJoined,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,field,cellAt,topicAt,test,canon,g22_0]
  let u := roll t path
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · apply rebase h.toHeld
      all_goals simp [u,path,trace,Located,roll,testJoined,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,field,cellAt,topicAt,test,canon,g22_0]
    all_goals simp [u,path,trace,Located,roll,testJoined,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,field,cellAt,topicAt,test,canon,g22_0]
  · simp [u,path,trace,Located,roll,testJoined,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,field,cellAt,topicAt,test,canon,g22_0]

theorem reloaded (e : Boundary rights c s)
    (h : At c s t (c.base+119))
    (slots : Slots c s t.mem cell topic count) :
    ∃ u, Segment rights c.base t (reload c) u ∧ At c s u (c.base+129) ∧
      u.mem = t.mem ∧ u.mxcsr = t.mxcsr ∧ ptr u = cell ∧ arg u = topic := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have cellAt := slots.cellAt
  have topicAt := slots.topicAt
  have g28_0 := (e.reads (c.frame+32) (.inl (.inr (.inr (.inr (.inl rfl))))))
  have g29_0 := (e.reads (c.frame+40) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret] at ip sp live img cellAt topicAt g28_0 g29_0
  let path : List (Fin 61) := [28, 29]
  have run : Located c.base t path ∧ trace t path = reload c ∧ (∀ o ∈ reload c, permits rights o) := by
    simp [path,trace,Located,roll,reload,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,g28_0,g29_0]
  let u := roll t path
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · apply rebase h.toHeld
      all_goals simp [u,path,trace,Located,roll,reload,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,g28_0,g29_0]
    all_goals simp [u,path,trace,Located,roll,reload,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,g28_0,g29_0]
  · simp [u,path,trace,Located,roll,reload,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,g28_0,g29_0]

end Libp2p.GossipPeerDown.X86_64
