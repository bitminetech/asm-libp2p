import Proofs.ShellCloseX86_64WindowsCache
namespace Libp2p.ShellClose.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


def AtClose (b : Word) (s : Cpu) (m : Mem) (n : Nat) (p d fd : Word) (u : Cpu) :=
  u.rip = api b ∧ u.ms = none ∧ Kept s u ∧ u.regs.rsp = link s ∧
  u.mem = (stash s m p (word n) d).writeSize .q (link s) (resume b) ∧
  u.regs.rcx = fd ∧ ret u = resume b

theorem sendStep {p d fd : Word} {n : Nat} {old : Mem}
    (e : Boundary r b s) (h : Good s old m)
    (state : StateAt b s 85 m v) (cur : cursor n p d v) (desc : v.regs.rdi = fd) :
    ∃ u, Single r b v (sendTrace b s) u ∧ AtClose b s m n p d fd u := by
  obtain ⟨ip,live,stk,held,mem⟩ := state
  obtain ⟨ptr,num,inc⟩ := cur
  have im := loaded e h.stable
  have w0 := (e.scratch 40 (by decide)).2
  have st1 := h.stable.word (p:=frame s+40) (v:=p) (fun x hx => Or.inl (Or.inl (scratch40 s x hx)))
  have im1 := loaded e st1
  have w1 := (e.scratch 48 (by decide)).2
  have st2 := st1.word (p:=frame s+48) (v:=(word n)) (fun x hx => Or.inl (Or.inl (scratch48 s x hx)))
  have im2 := loaded e st2
  have w2 := (e.scratch 56 (by decide)).2
  have st3 := st2.word (p:=frame s+56) (v:=d) (fun x hx => Or.inl (Or.inl (scratch56 s x hx)))
  have im3 := loaded e st3
  have push := e.linkW
  have target := e.apiTarget
  have ra : ((stash s m p (word n) d).writeSize .q (link s) (resume b)).readSize .q (link s) = resume b :=
    readStored _ _ _
  simp [api,resume,stash,store,word,link,BitVec.sub_eq_add_neg,BitVec.add_assoc] at target push ra
  simp [word] at im1 im2 im3 w0 w1 w2
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  apply execute (xs:=sendPath) e
  simp only [AtClose]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,noneSocket,sendPath,sendTrace,api,
    resume,ip,live,stk,mem,ptr,
    num,inc,desc,im,stash,k0,
    k1,k2,k3,k4,k5,k6,
    k7,k8,w0,im1,w1,im2,
    w2,im3,target,push,ra,link,
    ret,BitVec.sub_eq_add_neg]

end Libp2p.ShellClose.X86_64.Windows
