import Models.ShellFlushARM64MacOSLinked
import Proofs.ShellFlushARM64MacOSBegin
namespace Libp2p.ShellFlush.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {τ : Word} {q : ShellConnEvent.Request} {l : ShellDrop.Lease}


def AtChild (s : State) (addr back x d err : Word) (u : State) :=
  u.pc = addr ∧ u.status = .Running ∧ Held s u ∧ u.sp = frame s ∧
    u.readReg64 .lr = back ∧ cursor s x d err u

variable {x d err : Word}

def move1 (s : State) (m : Memory) (_x _d : Word) := store m (frame s+word 96) (1)
theorem moveOk1 (x d : Word) :
    Stable (Workspace τ s) m (move1 s m x d) := by
  unfold move1 store
  exact (reflStable (Workspace τ s) m).word (v:=1) (spaceSlot s 96 (by decide) (by decide))

def move2 (s : State) (m : Memory) (x d : Word) := store (move1 s m x d) (frame s+word 104) (0)
theorem moveOk2 (x d : Word) :
    Stable (Workspace τ s) m (move2 s m x d) := by
  unfold move2 store
  exact (moveOk1 (s:=s) (m:=m) x d).word (v:=0) (spaceSlot s 104 (by decide) (by decide))

def move3 (s : State) (m : Memory) (x d : Word) := store (move2 s m x d) (frame s+word 112) (d)
theorem moveOk3 (x d : Word) :
    Stable (Workspace τ s) m (move3 s m x d) := by
  unfold move3 store
  exact (moveOk2 (s:=s) (m:=m) x d).word (v:=d) (spaceSlot s 112 (by decide) (by decide))

def move4 (s : State) (m : Memory) (x d : Word) := store (move3 s m x d) (frame s+word 120) (x)
theorem moveOk4 (x d : Word) :
    Stable (Workspace τ s) m (move4 s m x d) := by
  unfold move4 store
  exact (moveOk3 (s:=s) (m:=m) x d).word (v:=x) (spaceSlot s 120 (by decide) (by decide))

def move5 (s : State) (m : Memory) (x d : Word) := store (move4 s m x d) (frame s+word 128) (0)
theorem moveOk5 (x d : Word) :
    Stable (Workspace τ s) m (move5 s m x d) := by
  unfold move5 store
  exact (moveOk4 (s:=s) (m:=m) x d).word (v:=0) (spaceSlot s 128 (by decide) (by decide))

def move6 (s : State) (m : Memory) (x d : Word) := store (move5 s m x d) (frame s+word 136) (d-x)
theorem moveOk6 (x d : Word) :
    Stable (Workspace τ s) m (move6 s m x d) := by
  unfold move6 store
  exact (moveOk5 (s:=s) (m:=m) x d).word (v:=d-x) (spaceSlot s 136 (by decide) (by decide))

def moveArgs (s : State) (m : Memory) (x d : Word) :=
  move6 s m x d

theorem moveSafe (x d : Word) :
    Stable (Workspace τ s) m (moveArgs s m x d) :=
  (moveOk6 x d)

theorem moveStep (e : Boundary τ b s q l) (_link : Linked τ b s q l)
    (safe : Stable (owned τ s q) s.mem m)
    (st : StateAt b s 152 m v) (c : cursor s x d err v) :
    ∃ u, Single b v (moveTrace b s) u ∧
      AtChild s (moveBase b) (b+188) x (d-x) err u ∧
      u.readReg64 .x0 = desc s ∧
      u.readReg64 .x1 = desc s ∧
      u.readReg64 (.gpr 2) = payload s ∧
      u.mem = moveArgs s m x d := by
  obtain ⟨ip,live,stk,held,mem⟩ := st
  obtain ⟨ct,ev,nv,dv,errReg⟩ := c
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv dv errReg
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  have w96 := (e.scratch 96 (by decide)).2
  rw [← safe.2.2.1] at w96
  have w104 := (e.scratch 104 (by decide)).2
  rw [← safe.2.2.1] at w104
  have st2 := thenWrite safe (localOnly (tempOnly (moveOk2 x d)))
  have im2 := loaded e st2
  have w112 := (e.scratch 112 (by decide)).2
  rw [← st2.2.2.1] at w112
  have w120 := (e.scratch 120 (by decide)).2
  rw [← st2.2.2.1] at w120
  have st4 := thenWrite safe (localOnly (tempOnly (moveOk4 x d)))
  have im4 := loaded e st4
  have w128 := (e.scratch 128 (by decide)).2
  rw [← st4.2.2.1] at w128
  have w136 := (e.scratch 136 (by decide)).2
  rw [← st4.2.2.1] at w136
  have last := loaded e (thenWrite safe (localOnly (tempOnly (moveOk6 x d))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,store,move1,move2,move3,move4,move5,move6] at w96 w104 im2 w112 w120 im4 w128 w136 last
  apply execute (xs:=movePath)
  simp only [AtChild,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    movePath,moveTrace,ip,live,stk,mem,
    ct,ev,nv,dv,errReg,im,
    payload,moveBase,desc,link,moveArgs,BitVec.sub_eq_add_neg,
    move1,move2,move3,move4,move5,move6,
    tp,vec,al,w96,w104,im2,
    w112,w120,im4,w128,w136,last]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert hj;decide
    have g1 : j ≠ 1#5 := by intro hz;subst j;revert hj;decide
    have g2 : j ≠ 2#5 := by intro hz;subst j;revert hj;decide
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert hj;decide
    have g9 : j ≠ 9#5 := by intro hz;subst j;revert hj;decide
    have g22 : j ≠ 22#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g0,g1,g2,g30,g9,g22,reg j hj]

def notify1 (s : State) (m : Memory) (_q : ShellConnEvent.Request) (_x : Word) := store m (frame s+word 96) (5)
theorem notifyOk1 (q : ShellConnEvent.Request) (x : Word) :
    Stable (Workspace τ s) m (notify1 s m q x) := by
  unfold notify1 store
  exact (reflStable (Workspace τ s) m).word (v:=5) (spaceSlot s 96 (by decide) (by decide))

def notify2 (s : State) (m : Memory) (q : ShellConnEvent.Request) (x : Word) := store (notify1 s m q x) (frame s+word 104) (q.handle)
theorem notifyOk2 (q : ShellConnEvent.Request) (x : Word) :
    Stable (Workspace τ s) m (notify2 s m q x) := by
  unfold notify2 store
  exact (notifyOk1 (s:=s) (m:=m) q x).word (v:=q.handle) (spaceSlot s 104 (by decide) (by decide))

def notify3 (s : State) (m : Memory) (q : ShellConnEvent.Request) (x : Word) := store (notify2 s m q x) (frame s+word 112) (x)
theorem notifyOk3 (q : ShellConnEvent.Request) (x : Word) :
    Stable (Workspace τ s) m (notify3 s m q x) := by
  unfold notify3 store
  exact (notifyOk2 (s:=s) (m:=m) q x).word (v:=x) (spaceSlot s 112 (by decide) (by decide))

def notifyArgs (s : State) (m : Memory) (q : ShellConnEvent.Request) (x : Word) :=
  notify3 s m q x

theorem notifySafe (q : ShellConnEvent.Request) (x : Word) :
    Stable (Workspace τ s) m (notifyArgs s m q x) :=
  (notifyOk3 q x)

theorem notifyStep (e : Boundary τ b s q l) (_link : Linked τ b s q l)
    (safe : Stable (owned τ s q) s.mem m)
    (st : StateAt b s 192 m v) (c : cursor s x d err v) (id : m.read64 (context s+8) = q.handle) :
    ∃ u, Single b v (notifyTrace b s) u ∧
      AtChild s (eventBase b) (b+224) x d err u ∧
      u.readReg64 .x0 = events s ∧
      u.readReg64 .x1 = desc s ∧
      u.mem = notifyArgs s m q x := by
  obtain ⟨ip,live,stk,held,mem⟩ := st
  obtain ⟨ct,ev,nv,dv,errReg⟩ := c
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv dv errReg
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  have read := safe.2.1 _ _ (e.read 8 (by decide))
  simp [word] at read id
  have w96 := (e.scratch 96 (by decide)).2
  rw [← safe.2.2.1] at w96
  have w104 := (e.scratch 104 (by decide)).2
  rw [← safe.2.2.1] at w104
  have st2 := thenWrite safe (localOnly (tempOnly (notifyOk2 q x)))
  have im2 := loaded e st2
  have w112 := (e.scratch 112 (by decide)).2
  rw [← st2.2.2.1] at w112
  have last := loaded e (thenWrite safe (localOnly (tempOnly (notifyOk3 q x))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,store,notify1,notify2,notify3] at w96 w104 im2 w112 last
  apply execute (xs:=notifyPath)
  simp only [AtChild,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    notifyPath,notifyTrace,ip,live,stk,mem,
    ct,ev,nv,dv,errReg,im,
    payload,eventBase,desc,link,notifyArgs,BitVec.sub_eq_add_neg,
    notify1,notify2,notify3,tp,vec,al,
    read,id,w96,w104,im2,w112,
    last]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert hj;decide
    have g1 : j ≠ 1#5 := by intro hz;subst j;revert hj;decide
    have g2 : j ≠ 2#5 := by intro hz;subst j;revert hj;decide
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert hj;decide
    have g3 : j ≠ 3#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g0,g1,g2,g30,g3,reg j hj]

def drop1 (s : State) (m : Memory) (err : Word) := store m (frame s+word 96) (err)
theorem dropOk1 (err : Word) :
    Stable (Workspace τ s) m (drop1 s m err) := by
  unfold drop1 store
  exact (reflStable (Workspace τ s) m).word (v:=err) (spaceSlot s 96 (by decide) (by decide))

def dropArgs (s : State) (m : Memory) (err : Word) :=
  drop1 s m err

theorem dropSafe (err : Word) :
    Stable (Workspace τ s) m (dropArgs s m err) :=
  (dropOk1 err)

theorem dropStep (e : Boundary τ b s q l) (_link : Linked τ b s q l)
    (safe : Stable (owned τ s q) s.mem m)
    (st : StateAt b s 240 m v) (c : cursor s x d err v) :
    ∃ u, Single b v (dropTrace b s) u ∧
      AtChild s (dropBase b) (b+264) x d err u ∧
      u.readReg64 .x0 = context s ∧
      u.readReg64 .x1 = events s ∧
      u.readReg64 (.gpr 2) = desc s ∧
      u.mem = dropArgs s m err := by
  obtain ⟨ip,live,stk,held,mem⟩ := st
  obtain ⟨ct,ev,nv,dv,errReg⟩ := c
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv dv errReg
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  have w96 := (e.scratch 96 (by decide)).2
  rw [← safe.2.2.1] at w96
  have last := loaded e (thenWrite safe (localOnly (tempOnly (dropOk1 err))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,store,drop1] at w96 last
  apply execute (xs:=dropPath)
  simp only [AtChild,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    dropPath,dropTrace,ip,live,stk,mem,
    ct,ev,nv,dv,errReg,im,
    payload,dropBase,desc,link,dropArgs,BitVec.sub_eq_add_neg,
    drop1,tp,vec,al,w96,last]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert hj;decide
    have g1 : j ≠ 1#5 := by intro hz;subst j;revert hj;decide
    have g2 : j ≠ 2#5 := by intro hz;subst j;revert hj;decide
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g0,g1,g2,g30,reg j hj]

end Libp2p.ShellFlush.ARM64.MacOS
