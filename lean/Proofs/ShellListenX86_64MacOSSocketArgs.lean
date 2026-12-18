import Proofs.ShellListenX86_64MacOSBranches
namespace Libp2p.ShellListen.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}

def openSocketMem1 (s : Cpu) (q : Request) (m : Mem) := store (m) (frame s+word 48) (family .macos q)
theorem openSocketMemOk1 : Stable (Workspace s) m (openSocketMem1 s q m) :=
  by unfold openSocketMem1 store; exact (reflStable (Workspace s) m).word (v:=family .macos q) (spaceSlot s 48 (by decide) (by decide))

def openSocketMem2 (s : Cpu) (q : Request) (m : Mem) := store (openSocketMem1 s q m) (frame s+word 56) (4)
theorem openSocketMemOk2 : Stable (Workspace s) m (openSocketMem2 s q m) :=
  by unfold openSocketMem2 store; exact (openSocketMemOk1 (s:=s) (q:=q) (m:=m)).word (v:=4) (spaceSlot s 56 (by decide) (by decide))

def openSocketMem3 (s : Cpu) (q : Request) (m : Mem) := store (openSocketMem2 s q m) (frame s+word 64) (4)
theorem openSocketMemOk3 : Stable (Workspace s) m (openSocketMem3 s q m) :=
  by unfold openSocketMem3 store; exact (openSocketMemOk2 (s:=s) (q:=q) (m:=m)).word (v:=4) (spaceSlot s 64 (by decide) (by decide))

def openSocketMem4 (s : Cpu) (q : Request) (m : Mem) := store (openSocketMem3 s q m) (frame s+word 72) (2)
theorem openSocketMemOk4 : Stable (Workspace s) m (openSocketMem4 s q m) :=
  by unfold openSocketMem4 store; exact (openSocketMemOk3 (s:=s) (q:=q) (m:=m)).word (v:=2) (spaceSlot s 72 (by decide) (by decide))

def openSocketMem5 (s : Cpu) (q : Request) (m : Mem) := store (openSocketMem4 s q m) (frame s+word 80) (1)
theorem openSocketMemOk5 : Stable (Workspace s) m (openSocketMem5 s q m) :=
  by unfold openSocketMem5 store; exact (openSocketMemOk4 (s:=s) (q:=q) (m:=m)).word (v:=1) (spaceSlot s 80 (by decide) (by decide))

def openSocketMem (b : Word) (s : Cpu) (q : Request) (m : Mem) := store (openSocketMem5 s q m) (link s) (openSocketRet b)
theorem openSocketMemOk : Stable (Workspace s) m (openSocketMem b s q m) := by
  unfold openSocketMem
  have st : Stable (Workspace s) m (openSocketMem5 s q m) := openSocketMemOk5
  unfold store; exact st.word (linkInside s)

theorem openSocketStep (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 86 m v) (c : cursor s q v) (dom : v.regs.rdi = family .macos q) :
    ∃ u, Single r b v (openSocketTrace b s) u ∧
      u.rip = openSocketPC b ∧ u.ms = none ∧ Held s u ∧ u.regs.rsp = link s ∧
      ret u = openSocketRet b ∧ cursor s q u ∧ u.regs.r13 = family .macos q ∧
      u.mem = openSocketMem b s q m ∧
      u.regs.rdi = frame s+48 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have w48 := (e.scratch 48 (by decide)).2
  have sl1 := thenWrite safe (widen (openSocketMemOk1 (s:=s) (q:=q) (m:=m)) (fun _ hit => .inl hit.1))
  have im1 := loaded e sl1
  have w56 := (e.scratch 56 (by decide)).2
  have sl2 := thenWrite safe (widen (openSocketMemOk2 (s:=s) (q:=q) (m:=m)) (fun _ hit => .inl hit.1))
  have im2 := loaded e sl2
  have w64 := (e.scratch 64 (by decide)).2
  have sl3 := thenWrite safe (widen (openSocketMemOk3 (s:=s) (q:=q) (m:=m)) (fun _ hit => .inl hit.1))
  have im3 := loaded e sl3
  have w72 := (e.scratch 72 (by decide)).2
  have sl4 := thenWrite safe (widen (openSocketMemOk4 (s:=s) (q:=q) (m:=m)) (fun _ hit => .inl hit.1))
  have im4 := loaded e sl4
  have w80 := (e.scratch 80 (by decide)).2
  have sl5 := thenWrite safe (widen (openSocketMemOk5 (s:=s) (q:=q) (m:=m)) (fun _ hit => .inl hit.1))
  have im5 := loaded e sl5
  simp [word,BitVec.add_assoc,store,openSocketMem1,openSocketMem2,openSocketMem3,openSocketMem4,openSocketMem5] at im1 w48 im2 w56 im3 w64 im4 w72 im5 w80
  have target := e.openSocketTarget
  simp [openSocketPC,BitVec.sub_eq_add_neg] at target
  have push := e.linkW
  simp [link,BitVec.sub_eq_add_neg] at push
  apply execute (xs:=openSocketPath) e
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,openSocketPath,
    openSocketTrace,openSocketMem,ip,live,stk,mem,
    im,openSocketRet,openSocketPC,desc,BitVec.sub_eq_add_neg,BitVec.add_assoc,
    ct,ev,nv,dom,k6,k7,
    k8,openSocketMem1,openSocketMem2,openSocketMem3,openSocketMem4,openSocketMem5,
    im1,w48,im2,w56,im3,w64,
    im4,w72,im5,w80,target,link,
    ret,readStored,push]

end Libp2p.ShellListen.X86_64.MacOS
