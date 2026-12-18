import Models.ShellFlushX86_64MacOSLinked
import Proofs.ShellFlushX86_64MacOSBegin
namespace Libp2p.ShellFlush.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {τ : Word} {q : ShellConnEvent.Request} {l : ShellDrop.Lease}


def AtChild (s : Cpu) (addr back x d err : Word) (u : Cpu) :=
  u.rip = addr ∧ u.ms = none ∧ Held s u ∧ u.regs.rsp = link s ∧
    ret u = back ∧ cursor s x d err u

variable {x d err : Word}

def move1 (s : Cpu) (m : Mem) (_x _d : Word) := store m (frame s+word 48) (1)
theorem moveOk1 (x d : Word) :
    Stable (Workspace τ s) m (move1 s m x d) := by
  unfold move1 store
  exact (reflStable (Workspace τ s) m).word (v:=1) (spaceSlot s 48 (by decide) (by decide))

def move2 (s : Cpu) (m : Mem) (x d : Word) := store (move1 s m x d) (frame s+word 56) (0)
theorem moveOk2 (x d : Word) :
    Stable (Workspace τ s) m (move2 s m x d) := by
  unfold move2 store
  exact (moveOk1 (s:=s) (m:=m) x d).word (v:=0) (spaceSlot s 56 (by decide) (by decide))

def move3 (s : Cpu) (m : Mem) (x d : Word) := store (move2 s m x d) (frame s+word 64) (d)
theorem moveOk3 (x d : Word) :
    Stable (Workspace τ s) m (move3 s m x d) := by
  unfold move3 store
  exact (moveOk2 (s:=s) (m:=m) x d).word (v:=d) (spaceSlot s 64 (by decide) (by decide))

def move4 (s : Cpu) (m : Mem) (x d : Word) := store (move3 s m x d) (frame s+word 72) (x)
theorem moveOk4 (x d : Word) :
    Stable (Workspace τ s) m (move4 s m x d) := by
  unfold move4 store
  exact (moveOk3 (s:=s) (m:=m) x d).word (v:=x) (spaceSlot s 72 (by decide) (by decide))

def move5 (s : Cpu) (m : Mem) (x d : Word) := store (move4 s m x d) (frame s+word 80) (0)
theorem moveOk5 (x d : Word) :
    Stable (Workspace τ s) m (move5 s m x d) := by
  unfold move5 store
  exact (moveOk4 (s:=s) (m:=m) x d).word (v:=0) (spaceSlot s 80 (by decide) (by decide))

def move6 (s : Cpu) (m : Mem) (x d : Word) := store (move5 s m x d) (frame s+word 88) (d-x)
theorem moveOk6 (x d : Word) :
    Stable (Workspace τ s) m (move6 s m x d) := by
  unfold move6 store
  exact (moveOk5 (s:=s) (m:=m) x d).word (v:=d-x) (spaceSlot s 88 (by decide) (by decide))

def moveArgs (s : Cpu) (m : Mem) (x d : Word) (b : Word) :=
  store (move6 s m x d) (link s) (b+190)

theorem moveSafe (x d : Word) :
    Stable (Workspace τ s) m (moveArgs s m x d b) :=
  thenWrite (moveOk6 x d) (push s _ _)

theorem moveStep (e : Boundary r τ b s q l) (linked : Linked r τ b s q l)
    (safe : Stable (owned τ s q) s.mem m)
    (st : StateAt b s 135 m v) (c : cursor s x d err v) :
    ∃ u, Single r b v (moveTrace b s) u ∧
      AtChild s (moveBase b) (b+190) x (d-x) err u ∧
      u.regs.rdi = desc s ∧
      u.regs.rsi = desc s ∧
      u.regs.rdx = payload s ∧
      u.mem = moveArgs s m x d b := by
  obtain ⟨ip,live,stk,held,mem⟩ := st
  obtain ⟨ct,ev,nv,dv,errReg⟩ := c
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have target := linked.moveTarget
  have pushW := e.linkW
  simp [moveBase,link,BitVec.sub_eq_add_neg] at target pushW
  have w48 := (e.scratch 48 (by decide)).2
  have st1 := thenWrite safe (localOnly (tempOnly (moveOk1 x d)))
  have im1 := loaded e st1
  have w56 := (e.scratch 56 (by decide)).2
  have st2 := thenWrite safe (localOnly (tempOnly (moveOk2 x d)))
  have im2 := loaded e st2
  have w64 := (e.scratch 64 (by decide)).2
  have st3 := thenWrite safe (localOnly (tempOnly (moveOk3 x d)))
  have im3 := loaded e st3
  have w72 := (e.scratch 72 (by decide)).2
  have st4 := thenWrite safe (localOnly (tempOnly (moveOk4 x d)))
  have im4 := loaded e st4
  have w80 := (e.scratch 80 (by decide)).2
  have st5 := thenWrite safe (localOnly (tempOnly (moveOk5 x d)))
  have im5 := loaded e st5
  have w88 := (e.scratch 88 (by decide)).2
  have last := loaded e (thenWrite safe (localOnly (tempOnly (moveOk6 x d))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,store,move1,move2,move3,move4,move5,move6] at w48 im1 w56 im2 w64 im3 w72 im4 w80 im5 w88 last
  apply execute (xs:=movePath) e
  simp only [AtChild,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,Held,movePath,moveTrace,ip,
    live,stk,mem,ct,ev,nv,
    dv,errReg,im,payload,moveBase,desc,
    link,moveArgs,BitVec.sub_eq_add_neg,move1,move2,move3,
    move4,move5,move6,k6,k7,k8,
    target,pushW,ret,readStored,w48,im1,
    w56,im2,w64,im3,w72,im4,
    w80,im5,w88,last]

def notify1 (s : Cpu) (m : Mem) (_q : ShellConnEvent.Request) (_x : Word) := store m (frame s+word 48) (5)
theorem notifyOk1 (q : ShellConnEvent.Request) (x : Word) :
    Stable (Workspace τ s) m (notify1 s m q x) := by
  unfold notify1 store
  exact (reflStable (Workspace τ s) m).word (v:=5) (spaceSlot s 48 (by decide) (by decide))

def notify2 (s : Cpu) (m : Mem) (q : ShellConnEvent.Request) (x : Word) := store (notify1 s m q x) (frame s+word 56) (q.handle)
theorem notifyOk2 (q : ShellConnEvent.Request) (x : Word) :
    Stable (Workspace τ s) m (notify2 s m q x) := by
  unfold notify2 store
  exact (notifyOk1 (s:=s) (m:=m) q x).word (v:=q.handle) (spaceSlot s 56 (by decide) (by decide))

def notify3 (s : Cpu) (m : Mem) (q : ShellConnEvent.Request) (x : Word) := store (notify2 s m q x) (frame s+word 64) (x)
theorem notifyOk3 (q : ShellConnEvent.Request) (x : Word) :
    Stable (Workspace τ s) m (notify3 s m q x) := by
  unfold notify3 store
  exact (notifyOk2 (s:=s) (m:=m) q x).word (v:=x) (spaceSlot s 64 (by decide) (by decide))

def notifyArgs (s : Cpu) (m : Mem) (q : ShellConnEvent.Request) (x : Word) (b : Word) :=
  store (notify3 s m q x) (link s) (b+234)

theorem notifySafe (q : ShellConnEvent.Request) (x : Word) :
    Stable (Workspace τ s) m (notifyArgs s m q x b) :=
  thenWrite (notifyOk3 q x) (push s _ _)

theorem notifyStep (e : Boundary r τ b s q l) (linked : Linked r τ b s q l)
    (safe : Stable (owned τ s q) s.mem m)
    (st : StateAt b s 194 m v) (c : cursor s x d err v) (id : m.readSize .q (context s+8) = q.handle) :
    ∃ u, Single r b v (notifyTrace b s) u ∧
      AtChild s (eventBase b) (b+234) x d err u ∧
      u.regs.rdi = events s ∧
      u.regs.rsi = desc s ∧
      u.mem = notifyArgs s m q x b := by
  obtain ⟨ip,live,stk,held,mem⟩ := st
  obtain ⟨ct,ev,nv,dv,errReg⟩ := c
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have target := linked.eventTarget
  have pushW := e.linkW
  simp [eventBase,link,BitVec.sub_eq_add_neg] at target pushW
  have read := (e.read 8 (by decide))
  simp [word] at read id
  have w48 := (e.scratch 48 (by decide)).2
  have st1 := thenWrite safe (localOnly (tempOnly (notifyOk1 q x)))
  have im1 := loaded e st1
  have w56 := (e.scratch 56 (by decide)).2
  have st2 := thenWrite safe (localOnly (tempOnly (notifyOk2 q x)))
  have im2 := loaded e st2
  have w64 := (e.scratch 64 (by decide)).2
  have last := loaded e (thenWrite safe (localOnly (tempOnly (notifyOk3 q x))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,store,notify1,notify2,notify3] at w48 im1 w56 im2 w64 last
  apply execute (xs:=notifyPath) e
  simp only [AtChild,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,Held,notifyPath,notifyTrace,ip,
    live,stk,mem,ct,ev,nv,
    dv,errReg,im,payload,eventBase,desc,
    link,notifyArgs,BitVec.sub_eq_add_neg,notify1,notify2,notify3,
    k6,k7,k8,target,pushW,ret,
    readStored,read,id,w48,im1,w56,
    im2,w64,last]

def drop1 (s : Cpu) (m : Mem) (err : Word) := store m (frame s+word 48) (err)
theorem dropOk1 (err : Word) :
    Stable (Workspace τ s) m (drop1 s m err) := by
  unfold drop1 store
  exact (reflStable (Workspace τ s) m).word (v:=err) (spaceSlot s 48 (by decide) (by decide))

def dropArgs (s : Cpu) (m : Mem) (err : Word) (b : Word) :=
  store (drop1 s m err) (link s) (b+276)

theorem dropSafe (err : Word) :
    Stable (Workspace τ s) m (dropArgs s m err b) :=
  thenWrite (dropOk1 err) (push s _ _)

theorem dropStep (e : Boundary r τ b s q l) (linked : Linked r τ b s q l)
    (safe : Stable (owned τ s q) s.mem m)
    (st : StateAt b s 252 m v) (c : cursor s x d err v) :
    ∃ u, Single r b v (dropTrace b s) u ∧
      AtChild s (dropBase b) (b+276) x d err u ∧
      u.regs.rdi = context s ∧
      u.regs.rsi = events s ∧
      u.regs.rdx = desc s ∧
      u.mem = dropArgs s m err b := by
  obtain ⟨ip,live,stk,held,mem⟩ := st
  obtain ⟨ct,ev,nv,dv,errReg⟩ := c
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have target := linked.dropTarget
  have pushW := e.linkW
  simp [dropBase,link,BitVec.sub_eq_add_neg] at target pushW
  have w48 := (e.scratch 48 (by decide)).2
  have last := loaded e (thenWrite safe (localOnly (tempOnly (dropOk1 err))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,store,drop1] at w48 last
  apply execute (xs:=dropPath) e
  simp only [AtChild,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,Held,dropPath,dropTrace,ip,
    live,stk,mem,ct,ev,nv,
    dv,errReg,im,payload,dropBase,desc,
    link,dropArgs,BitVec.sub_eq_add_neg,drop1,k6,k7,
    k8,target,pushW,ret,readStored,w48,
    last]

end Libp2p.ShellFlush.X86_64.MacOS
