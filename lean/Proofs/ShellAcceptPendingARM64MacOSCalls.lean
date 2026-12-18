import Proofs.ShellAcceptPendingARM64MacOSSearch
namespace Libp2p.ShellAcceptPending.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}


variable {dest slot : Word}

def outgoing (_s : State) (m : Memory) (_back : Word) :=
  m

def acceptMem1 (s : State) (_q : Request) (m : Memory) := store (m) (frame s+word 192) (128)
theorem acceptMemOk1 : Stable (stack s) m (acceptMem1 s q m) :=
  by unfold acceptMem1 store; exact (reflStable (stack s) m).word (v:=128) (stackSlot s 192 (by decide))

def acceptMem2 (s : State) (q : Request) (m : Memory) := store (acceptMem1 s q m) (frame s+word 200) (q.listener)
theorem acceptMemOk2 : Stable (stack s) m (acceptMem2 s q m) :=
  by unfold acceptMem2 store; exact (acceptMemOk1 (s:=s) (m:=m) (q:=q)).word (v:=q.listener) (stackSlot s 200 (by decide))

def acceptMem3 (s : State) (q : Request) (m : Memory) := store (acceptMem2 s q m) (frame s+word 208) (4)
theorem acceptMemOk3 : Stable (stack s) m (acceptMem3 s q m) :=
  by unfold acceptMem3 store; exact (acceptMemOk2 (s:=s) (m:=m) (q:=q)).word (v:=4) (stackSlot s 208 (by decide))

def acceptMem4 (s : State) (q : Request) (m : Memory) := store (acceptMem3 s q m) (frame s+word 216) (4)
theorem acceptMemOk4 : Stable (stack s) m (acceptMem4 s q m) :=
  by unfold acceptMem4 store; exact (acceptMemOk3 (s:=s) (m:=m) (q:=q)).word (v:=4) (stackSlot s 216 (by decide))

def acceptMem5 (s : State) (q : Request) (m : Memory) := store (acceptMem4 s q m) (frame s+word 224) (2)
theorem acceptMemOk5 : Stable (stack s) m (acceptMem5 s q m) :=
  by unfold acceptMem5 store; exact (acceptMemOk4 (s:=s) (m:=m) (q:=q)).word (v:=2) (stackSlot s 224 (by decide))

def acceptMem6 (s : State) (q : Request) (m : Memory) := store (acceptMem5 s q m) (frame s+word 232) (1)
theorem acceptMemOk6 : Stable (stack s) m (acceptMem6 s q m) :=
  by unfold acceptMem6 store; exact (acceptMemOk5 (s:=s) (m:=m) (q:=q)).word (v:=1) (stackSlot s 232 (by decide))

def acceptMem (s : State) (q : Request) (m : Memory) := acceptMem6 s q m
theorem acceptMemOk : Stable (stack s) m (acceptMem s q m) := acceptMemOk6 (q:=q)

theorem acceptStep (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 100 m v) (c : cursor s q v)
    (ptr : v.readReg64 (.gpr 23) = dest) (atSlot : v.readReg64 (.gpr 22) = slot) :
    ∃ u, Single b v (acceptTrace b s) u ∧
      u.pc = acceptPC b ∧ u.status = .Running ∧ Held s u ∧ u.sp = frame s ∧
      u.readReg64 .lr = acceptRet b ∧
      cursor s q u ∧ u.readReg64 (.gpr 23) = dest ∧ u.readReg64 (.gpr 22) = slot ∧
      u.mem = outgoing s (acceptMem s q m) (acceptRet b) ∧
      u.readReg64 .x0 = desc s+136 ∧
      u.readReg64 .x1 = desc s ∧
      u.readReg64 (.gpr 2) = desc s+128 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv ptr atSlot
  have w192 := (e.scratch 192 (by decide)).2
  rw [← safe.2.2.1] at w192
  have sl1 := thenWrite safe (localOnly (acceptMemOk1 (s:=s) (m:=m) (q:=q)))
  have im1 := loaded e sl1
  have w200 := (e.scratch 200 (by decide)).2
  rw [← sl1.2.2.1] at w200
  have sl2 := thenWrite safe (localOnly (acceptMemOk2 (s:=s) (m:=m) (q:=q)))
  have im2 := loaded e sl2
  have w208 := (e.scratch 208 (by decide)).2
  rw [← sl2.2.2.1] at w208
  have sl3 := thenWrite safe (localOnly (acceptMemOk3 (s:=s) (m:=m) (q:=q)))
  have im3 := loaded e sl3
  have w216 := (e.scratch 216 (by decide)).2
  rw [← sl2.2.2.1] at w216
  have sl4 := thenWrite safe (localOnly (acceptMemOk4 (s:=s) (m:=m) (q:=q)))
  have im4 := loaded e sl4
  have w224 := (e.scratch 224 (by decide)).2
  rw [← sl4.2.2.1] at w224
  have sl5 := thenWrite safe (localOnly (acceptMemOk5 (s:=s) (m:=m) (q:=q)))
  have im5 := loaded e sl5
  have w232 := (e.scratch 232 (by decide)).2
  rw [← sl4.2.2.1] at w232
  have sl6 := thenWrite safe (localOnly (acceptMemOk6 (s:=s) (m:=m) (q:=q)))
  have im6 := loaded e sl6
  simp [word,BitVec.add_assoc,store,acceptMem1,acceptMem2,acceptMem3,acceptMem4,acceptMem5,acceptMem6] at im1 w192 im2 w200 im3 w208 im4 w216 im5 w224 im6 w232
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  apply execute (xs:=acceptPath)
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    acceptPath,acceptTrace,acceptMem,outgoing,ip,live,
    stk,mem,im,acceptRet,acceptPC,desc,
    BitVec.sub_eq_add_neg,BitVec.add_assoc,ct,ev,nv,ptr,
    atSlot,tp,vec,acceptMem1,acceptMem2,acceptMem3,
    acceptMem4,acceptMem5,acceptMem6,im1,w192,im2,
    w200,im3,w208,im4,w216,im5,
    w224,im6,w232,al]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert hj;decide
    have g1 : j ≠ 1#5 := by intro hz;subst j;revert hj;decide
    have g2 : j ≠ 2#5 := by intro hz;subst j;revert hj;decide
    have g3 : j ≠ 3#5 := by intro hz;subst j;revert hj;decide
    have g4 : j ≠ 4#5 := by intro hz;subst j;revert hj;decide
    have g8 : j ≠ 8#5 := by intro hz;subst j;revert hj;decide
    have g9 : j ≠ 9#5 := by intro hz;subst j;revert hj;decide
    have g10 : j ≠ 10#5 := by intro hz;subst j;revert hj;decide
    have g24 : j ≠ 24#5 := by intro hz;subst j;revert hj;decide
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g0,g1,g2,g3,g4,g8,g9,g10,g24,g30,reg j hj]

def optionMem1 (s : State) (m : Memory) := store (m) (frame s+word 200) (1)
theorem optionMemOk1 : Stable (stack s) m (optionMem1 s m) :=
  by unfold optionMem1 store; exact (reflStable (stack s) m).word (v:=1) (stackSlot s 200 (by decide))

def optionMem (s : State) (_q : Request) (m : Memory) := optionMem1 s m
theorem optionMemOk : Stable (stack s) m (optionMem s q m) := optionMemOk1

theorem optionStep (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 164 m v) (c : cursor s q v)
    (ptr : v.readReg64 (.gpr 23) = dest) (atSlot : v.readReg64 (.gpr 22) = slot) (fd : Word) (value : v.readReg64 .x0 = fd) :
    ∃ u, Single b v (optionTrace b s) u ∧
      u.pc = api b ∧ u.status = .Running ∧ Held s u ∧ u.sp = frame s ∧
      u.readReg64 .lr = resume b ∧
      cursor s q u ∧ u.readReg64 (.gpr 23) = dest ∧ u.readReg64 (.gpr 22) = slot ∧ u.readReg64 (.gpr 24) = fd ∧
      u.mem = outgoing s (optionMem s q m) (resume b) ∧
      u.readReg64 .x0 = fd ∧
      u.readReg64 .x1 = 6 ∧
      u.readReg64 (.gpr 2) = 1 ∧
      u.readReg64 (.gpr 3) = frame s+200 ∧
      u.readReg64 (.gpr 4) = 4 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv ptr atSlot value
  have w200 := (e.scratch 200 (by decide)).2
  rw [← safe.2.2.1] at w200
  have sl1 := thenWrite safe (localOnly (optionMemOk1 (s:=s) (m:=m)))
  have im1 := loaded e sl1
  simp [word,BitVec.add_assoc,store,optionMem1] at im1 w200
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  apply execute (xs:=optionPath)
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    optionPath,optionTrace,optionMem,outgoing,ip,live,
    stk,mem,im,resume,api,desc,
    BitVec.sub_eq_add_neg,BitVec.add_assoc,ct,ev,nv,ptr,
    atSlot,value,tp,vec,optionMem1,im1,
    w200,al]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert hj;decide
    have g1 : j ≠ 1#5 := by intro hz;subst j;revert hj;decide
    have g2 : j ≠ 2#5 := by intro hz;subst j;revert hj;decide
    have g3 : j ≠ 3#5 := by intro hz;subst j;revert hj;decide
    have g4 : j ≠ 4#5 := by intro hz;subst j;revert hj;decide
    have g8 : j ≠ 8#5 := by intro hz;subst j;revert hj;decide
    have g9 : j ≠ 9#5 := by intro hz;subst j;revert hj;decide
    have g10 : j ≠ 10#5 := by intro hz;subst j;revert hj;decide
    have g24 : j ≠ 24#5 := by intro hz;subst j;revert hj;decide
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g0,g1,g2,g3,g4,g8,g9,g10,g24,g30,reg j hj]

end Libp2p.ShellAcceptPending.ARM64.MacOS
