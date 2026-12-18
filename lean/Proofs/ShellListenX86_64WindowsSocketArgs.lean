import Proofs.ShellListenX86_64WindowsBranches
namespace Libp2p.ShellListen.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}

def openSocketMem1 (s : Cpu) (q : Request) (m : Mem) := store (m) (frame s+word 0) (family .windows q)
theorem openSocketMemOk1 : Stable (Workspace s) m (openSocketMem1 s q m) :=
  by unfold openSocketMem1 store; exact (reflStable (Workspace s) m).word (v:=family .windows q) (spaceSlot s 0 (by decide) (by decide))

def openSocketMem (b : Word) (s : Cpu) (q : Request) (m : Mem) := store (openSocketMem1 s q m) (link s) (openSocketRet b)
theorem openSocketMemOk : Stable (Workspace s) m (openSocketMem b s q m) := by
  unfold openSocketMem
  have st : Stable (Workspace s) m (openSocketMem1 s q m) := openSocketMemOk1
  unfold store; exact st.word (linkInside s)

theorem openSocketStep (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 86 m v) (c : cursor s q v) (dom : v.regs.rdi = family .windows q) :
    ∃ u, Single r b v (openSocketTrace b s) u ∧
      u.rip = openSocketPC b ∧ u.ms = none ∧ Held s u ∧ u.regs.rsp = link s ∧
      ret u = openSocketRet b ∧ cursor s q u ∧ u.regs.r13 = family .windows q ∧
      u.mem = openSocketMem b s q m ∧
      u.regs.rdi = frame s+0 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have w0 := (e.scratch 0 (by decide)).2
  have sl1 := thenWrite safe (widen (openSocketMemOk1 (s:=s) (q:=q) (m:=m)) (fun _ hit => .inl hit.1))
  have im1 := loaded e sl1
  simp [word,BitVec.add_assoc,store,openSocketMem1] at im1 w0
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
    k8,openSocketMem1,im1,w0,target,link,
    ret,readStored,push]

end Libp2p.ShellListen.X86_64.Windows
