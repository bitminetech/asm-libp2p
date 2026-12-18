import Proofs.ShellListenARM64MacOSBranches
namespace Libp2p.ShellListen.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}

def openSocketMem1 (s : State) (q : Request) (m : Memory) := store (m) (frame s+word 96) (family .macos q)
theorem openSocketMemOk1 : Stable (Workspace s) m (openSocketMem1 s q m) :=
  by unfold openSocketMem1 store; exact (reflStable (Workspace s) m).word (v:=family .macos q) (spaceSlot s 96 (by decide) (by decide))

def openSocketMem2 (s : State) (q : Request) (m : Memory) := store (openSocketMem1 s q m) (frame s+word 104) (4)
theorem openSocketMemOk2 : Stable (Workspace s) m (openSocketMem2 s q m) :=
  by unfold openSocketMem2 store; exact (openSocketMemOk1 (s:=s) (q:=q) (m:=m)).word (v:=4) (spaceSlot s 104 (by decide) (by decide))

def openSocketMem3 (s : State) (q : Request) (m : Memory) := store (openSocketMem2 s q m) (frame s+word 112) (4)
theorem openSocketMemOk3 : Stable (Workspace s) m (openSocketMem3 s q m) :=
  by unfold openSocketMem3 store; exact (openSocketMemOk2 (s:=s) (q:=q) (m:=m)).word (v:=4) (spaceSlot s 112 (by decide) (by decide))

def openSocketMem4 (s : State) (q : Request) (m : Memory) := store (openSocketMem3 s q m) (frame s+word 120) (2)
theorem openSocketMemOk4 : Stable (Workspace s) m (openSocketMem4 s q m) :=
  by unfold openSocketMem4 store; exact (openSocketMemOk3 (s:=s) (q:=q) (m:=m)).word (v:=2) (spaceSlot s 120 (by decide) (by decide))

def openSocketMem5 (s : State) (q : Request) (m : Memory) := store (openSocketMem4 s q m) (frame s+word 128) (1)
theorem openSocketMemOk5 : Stable (Workspace s) m (openSocketMem5 s q m) :=
  by unfold openSocketMem5 store; exact (openSocketMemOk4 (s:=s) (q:=q) (m:=m)).word (v:=1) (spaceSlot s 128 (by decide) (by decide))

def openSocketMem (_b : Word) (s : State) (q : Request) (m : Memory) := openSocketMem5 s q m
theorem openSocketMemOk : Stable (Workspace s) m (openSocketMem b s q m) := by
  unfold openSocketMem
  have st : Stable (Workspace s) m (openSocketMem5 s q m) := openSocketMemOk5
  exact st

theorem openSocketStep (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 80 m v) (c : cursor s q v) (dom : v.readReg64 .x0 = family .macos q) :
    ∃ u, Single b v (openSocketTrace b s) u ∧
      u.pc = openSocketPC b ∧ u.status = .Running ∧ Held s u ∧ u.sp = frame s ∧
      u.readReg64 .lr = openSocketRet b ∧ cursor s q u ∧ u.readReg64 (.gpr 22) = family .macos q ∧
      u.mem = openSocketMem b s q m ∧
      u.readReg64 .x0 = frame s+96 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv dom
  have w96 := (e.scratch 96 (by decide)).2
  rw [← safe.2.2.1] at w96
  have sl1 := thenWrite safe (widen (openSocketMemOk1 (s:=s) (q:=q) (m:=m)) (fun _ hit => .inl hit.1))
  have im1 := loaded e sl1
  have w104 := (e.scratch 104 (by decide)).2
  rw [← sl1.2.2.1] at w104
  have sl2 := thenWrite safe (widen (openSocketMemOk2 (s:=s) (q:=q) (m:=m)) (fun _ hit => .inl hit.1))
  have im2 := loaded e sl2
  have w112 := (e.scratch 112 (by decide)).2
  rw [← sl1.2.2.1] at w112
  have sl3 := thenWrite safe (widen (openSocketMemOk3 (s:=s) (q:=q) (m:=m)) (fun _ hit => .inl hit.1))
  have im3 := loaded e sl3
  have w120 := (e.scratch 120 (by decide)).2
  rw [← sl3.2.2.1] at w120
  have sl4 := thenWrite safe (widen (openSocketMemOk4 (s:=s) (q:=q) (m:=m)) (fun _ hit => .inl hit.1))
  have im4 := loaded e sl4
  have w128 := (e.scratch 128 (by decide)).2
  rw [← sl3.2.2.1] at w128
  have sl5 := thenWrite safe (widen (openSocketMemOk5 (s:=s) (q:=q) (m:=m)) (fun _ hit => .inl hit.1))
  have im5 := loaded e sl5
  simp [word,BitVec.add_assoc,store,openSocketMem1,openSocketMem2,openSocketMem3,openSocketMem4,openSocketMem5] at im1 w96 im2 w104 im3 w112 im4 w120 im5 w128
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  apply execute (xs:=openSocketPath)
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    openSocketPath,openSocketTrace,openSocketMem,ip,live,stk,
    mem,im,openSocketRet,openSocketPC,desc,BitVec.sub_eq_add_neg,
    BitVec.add_assoc,ct,ev,nv,dom,tp,
    vec,openSocketMem1,openSocketMem2,openSocketMem3,openSocketMem4,openSocketMem5,
    im1,w96,im2,w104,im3,w112,
    im4,w120,im5,w128,al]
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
    have g22 : j ≠ 22#5 := by intro hz;subst j;revert hj;decide
    have g23 : j ≠ 23#5 := by intro hz;subst j;revert hj;decide
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g0,g1,g2,g3,g4,g8,g9,g10,g22,g23,g30,reg j hj]

end Libp2p.ShellListen.ARM64.MacOS
