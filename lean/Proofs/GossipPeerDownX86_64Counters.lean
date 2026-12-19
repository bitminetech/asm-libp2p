import Proofs.CandidatesX86_64Flow
import Proofs.GossipPeerDownX86_64Called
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
set_option maxHeartbeats 1500000


variable {cell topic count : Word} {row : Row}

theorem move (h : Held c s t) (live : u.ms = none)
    (mem : Stable c.owned s.mem u.mem)
    (regs : ScoreMeshLeave.X86_64.saved u = ScoreMeshLeave.X86_64.saved t) :
    Held c s u := ⟨live,mem,regs.trans h.saved⟩

theorem removeSubscriber (e : Boundary rights c s)
    (h : At c s t (c.base+129))
    (cellAt : ptr t = cell) (topicAt : arg t = topic) (occ : c.a.atRow cell topic row)
    (memAt : peek t.mem cell = member row)
    (peersAt : peek t.mem (topic+312) = row.peers) :
    ∃ u, Segment rights c.base t (subscriptions c cell topic) u ∧ At c s u (c.base+156) ∧
      u.mem = poke t.mem (topic+312) (peers row) ∧ u.mxcsr = t.mxcsr ∧ ptr u = cell ∧ arg u = topic ∧ u.regs.rax = member row ∧ u.regs.rdx = peers row := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have stable := storeStable (x:=topic+312) e h.stable (.inr (Args.changing occ (by simp [rowWrite]))) (peers row)
  have g30_0 := (e.reads (cell) (.inr (.inl (Args.containsRow occ (by simp [rowWord,topicWord,cellWord])))))
  have g33_0 := (e.reads (topic+312) (.inr (.inl (Args.containsRow occ (by simp [rowWord,topicWord,cellWord])))))
  have g35_0 := (e.writes (topic+312) (.inr (Args.changing occ (by simp [rowWrite]))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,fanout,-BitVec.or_eq_zero_iff] at ip sp live img cellAt topicAt memAt peersAt g30_0 g33_0 g35_0
  let path : List (Fin 61) := [30, 31, 32, 33, 34, 35]
  have run : Located c.base t path ∧ trace t path = subscriptions c cell topic ∧ (∀ o ∈ subscriptions c cell topic, permits rights o) := by
    simp [path,trace,Located,roll,subscriptions,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,memAt,peersAt,g30_0,g33_0,g35_0,peers,fanout,shiftRight,zero,Value.writeView,Regs.get]
  let u := roll t path
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · have memory : u.mem = poke t.mem (topic+312) (peers row) := by
        simp [u,path,trace,Located,roll,subscriptions,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,memAt,peersAt,g30_0,g33_0,g35_0,peers,fanout,shiftRight,zero,Value.writeView,Regs.get]
      apply move h.toHeld _ (memory.symm ▸ stable)
      all_goals simp [u,path,trace,Located,roll,subscriptions,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,memAt,peersAt,g30_0,g33_0,g35_0,peers,fanout,shiftRight,zero,Value.writeView,Regs.get]
    all_goals simp [u,path,trace,Located,roll,subscriptions,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,memAt,peersAt,g30_0,g33_0,g35_0,peers,fanout,shiftRight,zero,Value.writeView,Regs.get]
  · simp [u,path,trace,Located,roll,subscriptions,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,memAt,peersAt,g30_0,g33_0,g35_0,peers,fanout,shiftRight,zero,Value.writeView,Regs.get]
theorem removeFanout (e : Boundary rights c s)
    (h : At c s t (c.base+156))
    (cellAt : ptr t = cell) (topicAt : arg t = topic) (occ : c.a.atRow cell topic row)
    (memberAt : t.regs.rax = member row)
    (sub : t.regs.rdx = peers row)
    (fanAt : peek t.mem (topic+296) = row.fanout) :
    ∃ u, Segment rights c.base t (fanouts c cell topic) u ∧ At c s u (c.base+186) ∧
      u.mem = poke (poke t.mem (topic+296) (fanout row)) cell 0 ∧ u.mxcsr = t.mxcsr ∧ ptr u = cell ∧ arg u = topic ∧ u.regs.rdx = peers row ∧ u.regs.r8 = fanout row ∧ u.regs.rax = 0 := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have first := storeStable (x:=topic+296) e h.stable (.inr (Args.changing occ (by simp [rowWrite]))) (fanout row)
  have stable := storeStable (x:=cell) e first (.inr (Args.changing occ (by simp [rowWrite]))) 0
  have imgAfter := loaded e first
  have wAfter := (e.writes cell (.inr (Args.changing occ (by simp [rowWrite]))))
  have g38_0 := (e.reads (topic+296) (.inr (.inl (Args.containsRow occ (by simp [rowWord,topicWord,cellWord])))))
  have g40_0 := (e.writes (topic+296) (.inr (Args.changing occ (by simp [rowWrite]))))
  have g42_0 := (e.writes (cell) (.inr (Args.changing occ (by simp [rowWrite]))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,fanout,-BitVec.or_eq_zero_iff] at ip sp live img cellAt topicAt memberAt sub fanAt imgAfter wAfter g38_0 g40_0 g42_0
  let path : List (Fin 61) := [36, 37, 38, 39, 40, 41, 42]
  have run : Located c.base t path ∧ trace t path = fanouts c cell topic ∧ (∀ o ∈ fanouts c cell topic, permits rights o) := by
    simp [path,trace,Located,roll,fanouts,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,memberAt,sub,fanAt,imgAfter,wAfter,g38_0,g40_0,g42_0,peers,fanout,shiftRight,zero,Value.writeView,Regs.get]
  let u := roll t path
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · have memory : u.mem = poke (poke t.mem (topic+296) (fanout row)) cell 0 := by
        simp [u,path,trace,Located,roll,fanouts,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,memberAt,sub,fanAt,imgAfter,wAfter,g38_0,g40_0,g42_0,peers,fanout,shiftRight,zero,Value.writeView,Regs.get]
      apply move h.toHeld _ (memory.symm ▸ stable)
      all_goals simp [u,path,trace,Located,roll,fanouts,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,memberAt,sub,fanAt,imgAfter,wAfter,g38_0,g40_0,g42_0,peers,fanout,shiftRight,zero,Value.writeView,Regs.get]
    all_goals simp [u,path,trace,Located,roll,fanouts,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,memberAt,sub,fanAt,imgAfter,wAfter,g38_0,g40_0,g42_0,peers,fanout,shiftRight,zero,Value.writeView,Regs.get]
  · simp [u,path,trace,Located,roll,fanouts,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,memberAt,sub,fanAt,imgAfter,wAfter,g38_0,g40_0,g42_0,peers,fanout,shiftRight,zero,Value.writeView,Regs.get]
theorem tidy (e : Boundary rights c s)
    (h : At c s t (c.base+186))
    (cellAt : ptr t = cell) (topicAt : arg t = topic) (occ : c.a.atRow cell topic row)
    (flagsAt : peek t.mem (topic+8) = row.leave.departure.flags)
    (meshAt : peek t.mem (topic+288) = mesh row)
    (sub : t.regs.rdx = peers row)
    (fan : t.regs.r8 = fanout row)
    (zeroAt : t.regs.rax = 0)
    (gate : ((row.leave.departure.flags ||| peers row) ||| mesh row) ||| fanout row = 0#64) :
    ∃ u, Segment rights c.base t (testRelease c topic) u ∧ At c s u (c.base+208) ∧
      u.mem = t.mem ∧ u.mxcsr = t.mxcsr ∧ ptr u = cell ∧ arg u = topic ∧ u.regs.rax = 0 := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have canon := e.target 211 (by decide)
  have g43_0 := (e.reads (topic+8) (.inr (.inl (Args.containsRow occ (by simp [rowWord,topicWord,cellWord])))))
  have g44_0 := (e.reads (topic+288) (.inr (.inl (Args.containsRow occ (by simp [rowWord,topicWord,cellWord])))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,fanout,-BitVec.or_eq_zero_iff] at ip sp live img cellAt topicAt flagsAt meshAt sub fan zeroAt gate canon g43_0 g44_0
  let path : List (Fin 61) := [43, 44, 45, 46, 47, 48]
  have run : Located c.base t path ∧ trace t path = testRelease c topic ∧ (∀ o ∈ testRelease c topic, permits rights o) := by
    simp [path,trace,Located,roll,testRelease,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,flagsAt,meshAt,sub,fan,zeroAt,-BitVec.or_eq_zero_iff,gate,canon,g43_0,g44_0]
  let u := roll t path
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · apply rebase h.toHeld
      all_goals simp [u,path,trace,Located,roll,testRelease,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,flagsAt,meshAt,sub,fan,zeroAt,-BitVec.or_eq_zero_iff,gate,canon,g43_0,g44_0]
    all_goals simp [u,path,trace,Located,roll,testRelease,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,flagsAt,meshAt,sub,fan,zeroAt,-BitVec.or_eq_zero_iff,gate,canon,g43_0,g44_0]
  · simp [u,path,trace,Located,roll,testRelease,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,flagsAt,meshAt,sub,fan,zeroAt,-BitVec.or_eq_zero_iff,gate,canon,g43_0,g44_0]
theorem retain (e : Boundary rights c s)
    (h : At c s t (c.base+186))
    (cellAt : ptr t = cell) (topicAt : arg t = topic) (occ : c.a.atRow cell topic row)
    (flagsAt : peek t.mem (topic+8) = row.leave.departure.flags)
    (meshAt : peek t.mem (topic+288) = mesh row)
    (sub : t.regs.rdx = peers row)
    (fan : t.regs.r8 = fanout row)
    (zeroAt : t.regs.rax = 0)
    (gate : ((row.leave.departure.flags ||| peers row) ||| mesh row) ||| fanout row ≠ 0#64) :
    ∃ u, Segment rights c.base t (testRelease c topic) u ∧ At c s u (c.base+211) ∧
      u.mem = t.mem ∧ u.mxcsr = t.mxcsr ∧ ptr u = cell ∧ arg u = topic ∧ u.regs.rax = 0 := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have canon := e.target 211 (by decide)
  have g43_0 := (e.reads (topic+8) (.inr (.inl (Args.containsRow occ (by simp [rowWord,topicWord,cellWord])))))
  have g44_0 := (e.reads (topic+288) (.inr (.inl (Args.containsRow occ (by simp [rowWord,topicWord,cellWord])))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,fanout,-BitVec.or_eq_zero_iff] at ip sp live img cellAt topicAt flagsAt meshAt sub fan zeroAt gate canon g43_0 g44_0
  let path : List (Fin 61) := [43, 44, 45, 46, 47, 48]
  have run : Located c.base t path ∧ trace t path = testRelease c topic ∧ (∀ o ∈ testRelease c topic, permits rights o) := by
    simp [path,trace,Located,roll,testRelease,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,flagsAt,meshAt,sub,fan,zeroAt,-BitVec.or_eq_zero_iff,gate,canon,g43_0,g44_0]
  let u := roll t path
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · apply rebase h.toHeld
      all_goals simp [u,path,trace,Located,roll,testRelease,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,flagsAt,meshAt,sub,fan,zeroAt,-BitVec.or_eq_zero_iff,gate,canon,g43_0,g44_0]
    all_goals simp [u,path,trace,Located,roll,testRelease,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,flagsAt,meshAt,sub,fan,zeroAt,-BitVec.or_eq_zero_iff,gate,canon,g43_0,g44_0]
  · simp [u,path,trace,Located,roll,testRelease,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,flagsAt,meshAt,sub,fan,zeroAt,-BitVec.or_eq_zero_iff,gate,canon,g43_0,g44_0]
theorem clearUsed (e : Boundary rights c s)
    (h : At c s t (c.base+208))
    (cellAt : ptr t = cell) (topicAt : arg t = topic) (occ : c.a.atRow cell topic row)
    (zeroAt : t.regs.rax = 0) :
    ∃ u, Segment rights c.base t (release c topic) u ∧ At c s u (c.base+211) ∧
      u.mem = poke t.mem topic 0 ∧ u.mxcsr = t.mxcsr ∧ ptr u = cell ∧ arg u = topic := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have stable := storeStable (x:=topic) e h.stable (.inr (Args.changing occ (by simp [rowWrite]))) 0
  have g49_0 := (e.writes (topic) (.inr (Args.changing occ (by simp [rowWrite]))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,fanout,-BitVec.or_eq_zero_iff] at ip sp live img cellAt topicAt zeroAt g49_0
  let path : List (Fin 61) := [49]
  have run : Located c.base t path ∧ trace t path = release c topic ∧ (∀ o ∈ release c topic, permits rights o) := by
    simp [path,trace,Located,roll,release,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,zeroAt,g49_0,peers,fanout,shiftRight,zero,Value.writeView,Regs.get]
  let u := roll t path
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · have memory : u.mem = poke t.mem topic 0 := by
        simp [u,path,trace,Located,roll,release,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,zeroAt,g49_0,peers,fanout,shiftRight,zero,Value.writeView,Regs.get]
      apply move h.toHeld _ (memory.symm ▸ stable)
      all_goals simp [u,path,trace,Located,roll,release,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,zeroAt,g49_0,peers,fanout,shiftRight,zero,Value.writeView,Regs.get]
    all_goals simp [u,path,trace,Located,roll,release,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,zeroAt,g49_0,peers,fanout,shiftRight,zero,Value.writeView,Regs.get]
  · simp [u,path,trace,Located,roll,release,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,cellAt,topicAt,zeroAt,g49_0,peers,fanout,shiftRight,zero,Value.writeView,Regs.get]

end Libp2p.GossipPeerDown.X86_64
