import Proofs.PeerDownX86_64Choose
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


theorem deadline (e : Boundary rights c s) (h : At c s t (c.base+244))
    (req : arg t = c.a.request) (peer : t.regs.rdx = c.a.peer) (delay : t.regs.rcx = c.a.q.retention)
    (old : Original c.a (peek t.mem)) :
    ∃ u, Segment rights c.base t (deadlineEvents c) u ∧ At c s u (c.base+258) ∧
      u.mem = (poke t.mem (c.a.peer+152) (expiry c.a.q)) ∧ u.mxcsr = t.mxcsr ∧ u.regs.rdx = c.a.peer ∧ u.regs.rax = (1#32 ++ c.a.q.generation) := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have g48_0 := (e.reads (c.a.request+8) (.inr (.inr (.inl (.inl (.inr (.inl rfl)))))))
  have g49_0 := (e.writes (c.a.peer+152) (.inr (.inl (.inr (.inr (.inr (.inr rfl)))))))
  have d49_0 := storeStable (x:=c.a.peer+152) e h.stable (.inr (.inl (.inr (.inr (.inr (.inr rfl)))))) (expiry c.a.q)
  have img49 := loaded e d49_0
  have g50_0 := (e.reads (c.a.peer) (.inr (.inl (.inl (.inl (.inl rfl))))))
  have gen : peek (poke t.mem (c.a.peer+152) (expiry c.a.q)) c.a.peer = (1#32 ++ c.a.q.generation) := by
    rw [loadStore (m:=t.mem) (x:=c.a.peer+152) (y:=c.a.peer) e
      (.inr (.inl (.inr (.inr (.inr (.inr rfl)))))) (.inr (.inl (.inl (.inl (.inl rfl))))),writeView,if_neg (by bv_omega)]
    exact old.generation
  have now := old.now
  have commute := BitVec.add_comm c.a.q.retention c.a.q.departure.now
  simp [expiry,word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret] at ip sp live img gen now req peer delay commute g48_0 g49_0 img49 g50_0
  let path : List (Fin 69) := [48, 49, 50]
  have run : Located c.base t path ∧ trace t path = deadlineEvents c ∧ (∀ o ∈ deadlineEvents c, permits rights o) := by
    simp [path,trace,Located,roll,deadlineEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,gen,now,req,peer,delay,commute,g48_0,g49_0,img49,g50_0,expiry]
  let u := roll t path
  have memory : u.mem = (poke t.mem (c.a.peer+152) (expiry c.a.q)) := by
    simp [u,path,trace,Located,roll,deadlineEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,gen,now,req,peer,delay,commute,g48_0,g49_0,img49,g50_0,expiry]
  have stable : Stable c.owned s.mem u.mem := memory.symm ▸ d49_0
  have held : Held c s u := by
    apply move h.toHeld _ stable
    all_goals simp [u,path,trace,Located,roll,deadlineEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,gen,now,req,peer,delay,commute,g48_0,g49_0,img49,g50_0,expiry]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨held,?_,?_⟩,memory,?_⟩
  all_goals simp [u,path,trace,Located,roll,deadlineEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,gen,now,req,peer,delay,commute,g48_0,g49_0,img49,g50_0,expiry]

theorem advanceHeader (e : Boundary rights c s) (h : At c s t (c.base+258))
    (raw : Word) (peer : t.regs.rdx = c.a.peer) (value : t.regs.rax = raw) :
    ∃ u, Segment rights c.base t (advanceHeaderEvents c) u ∧ At c s u (c.base+284) ∧
      u.mem = t.mem ∧ u.mxcsr = t.mxcsr ∧ u.regs.rdx = c.a.peer ∧ u.regs.rax = (((raw + 1) <<< 32) >>> 32) + 8589934592 := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  simp [expiry,word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret] at ip sp live img peer value
  let path : List (Fin 69) := [51, 52, 53, 54, 55, 56]
  have run : Located c.base t path ∧ trace t path = advanceHeaderEvents c ∧ (∀ o ∈ advanceHeaderEvents c, permits rights o) := by
    simp [path,trace,Located,roll,advanceHeaderEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,peer,value]
  let u := roll t path
  have memory : u.mem = t.mem := by
    simp [u,path,trace,Located,roll,advanceHeaderEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,peer,value]
  have stable : Stable c.owned s.mem u.mem := by rw [memory]; exact h.stable
  have held : Held c s u := by
    apply move h.toHeld _ stable
    all_goals simp [u,path,trace,Located,roll,advanceHeaderEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,peer,value]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨held,?_,?_⟩,memory,?_⟩
  all_goals simp [u,path,trace,Located,roll,advanceHeaderEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,peer,value]

theorem saveHeader (e : Boundary rights c s) (h : At c s t (c.base+284))
    (updated : Word) (peer : t.regs.rdx = c.a.peer) (value : t.regs.rax = updated) :
    ∃ u, Segment rights c.base t (saveHeaderEvents c) u ∧ At c s u (c.base+316) ∧
      u.mem = (poke t.mem (c.a.peer) (updated)) ∧ u.mxcsr = t.mxcsr := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have g57_0 := (e.writes (c.a.peer) (.inr (.inl (.inl rfl))))
  have d57_0 := storeStable (x:=c.a.peer) e h.stable (.inr (.inl (.inl rfl))) (updated)
  have img57 := loaded e d57_0
  have canonicalAt := e.target 316 (by decide)
  simp [expiry,word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret] at ip sp live img peer value g57_0 img57 canonicalAt
  let path : List (Fin 69) := [57, 58]
  have run : Located c.base t path ∧ trace t path = saveHeaderEvents c ∧ (∀ o ∈ saveHeaderEvents c, permits rights o) := by
    simp [path,trace,Located,roll,saveHeaderEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,peer,value,g57_0,img57,canonicalAt]
  let u := roll t path
  have memory : u.mem = (poke t.mem (c.a.peer) (updated)) := by
    simp [u,path,trace,Located,roll,saveHeaderEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,peer,value,g57_0,img57,canonicalAt]
  have stable : Stable c.owned s.mem u.mem := memory.symm ▸ d57_0
  have held : Held c s u := by
    apply move h.toHeld _ stable
    all_goals simp [u,path,trace,Located,roll,saveHeaderEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,peer,value,g57_0,img57,canonicalAt]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨held,?_,?_⟩,memory,?_⟩
  all_goals simp [u,path,trace,Located,roll,saveHeaderEvents,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,shiftLeft,shiftRight,Candidates.X86_64.logic_e,Candidates.X86_64.logic_ne,Value.isZero,ShellSize.X86_64.trunc_quad,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,read,write,ret,ip,sp,live,img,peer,value,g57_0,img57,canonicalAt]

theorem retain (e : Boundary rights c s) (h : At c s t (c.base+244))
    (req : arg t = c.a.request) (peer : t.regs.rdx = c.a.peer) (delay : t.regs.rcx = c.a.q.retention)
    (old : Original c.a (peek t.mem)) (on : retained c.a.q) :
    ∃ u, Segment rights c.base t (retainEvents c) u ∧ At c s u (c.base+316) ∧
      u.mem = (poke (poke t.mem (c.a.peer+152) (expiry c.a.q)) (c.a.peer) (nextSlot c.a.q)) ∧ u.mxcsr = t.mxcsr := by
  obtain ⟨v,f,hv,mv,flags,ptrAt,raw⟩ := deadline e h req peer delay old
  obtain ⟨w,g,hw,mw,fw,pw,val⟩ := advanceHeader e hv _ ptrAt raw
  have updated := val.trans (nextShift c.a.q on)
  obtain ⟨u,k,hu,mu,ctl⟩ := saveHeader e hw _ pw updated
  rw [mw,mv] at mu
  exact ⟨u,f.append (g.append k),hu,mu,ctl.trans (fw.trans flags)⟩

theorem retainFrame (_e : Boundary rights c s)
    (mem : u.mem = (poke (poke t.mem (c.a.peer+152) (expiry c.a.q)) (c.a.peer) (nextSlot c.a.q))) :
    Stable c.a.cleaned t.mem u.mem := by
  have d0 := unchanged t.mem c.a.cleaned
  have d1 := d0.word (p:=c.a.peer+152) (v:=expiry c.a.q) (fun b hit =>
    Args.cleanWord (.inr (.inr (.inr (.inr rfl)))) hit)
  have d2 := d1.word (p:=c.a.peer) (v:=nextSlot c.a.q) (fun b hit =>
    Args.cleanWord (.inl rfl) hit)
  exact mem.symm ▸ d2

end Libp2p.PeerDown.X86_64
