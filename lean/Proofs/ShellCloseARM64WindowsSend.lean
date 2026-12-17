import Proofs.ShellCloseARM64WindowsCache
namespace Libp2p.ShellClose.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


def AtClose (b : Word) (s : State) (m : Memory) (n : Nat) (p d fd : Word) (u : State) :=
  u.pc = api b ∧ u.status = .Running ∧ Held s u ∧ u.sp = frame s ∧
  u.mem = stash s m p (word n) d ∧
  u.readReg64 .x0 = fd ∧ u.readReg64 .lr = resume b

theorem sendStep {p d fd : Word} {n : Nat} {old : Memory}
    (e : Boundary b s) (h : Good s old m)
    (state : StateAt b s 84 m v) (cur : cursor n p d v) (desc : v.readReg64 .x0 = fd) :
    ∃ u, Single b v (sendTrace b s) u ∧ AtClose b s m n p d fd u := by
  obtain ⟨ip,live,stk,held,mem⟩ := state
  obtain ⟨ptr,num,inc⟩ := cur
  have im := loaded e h.stable
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  have w0 := (e.scratch 24 (by decide)).2
  have wa0 := h.stable.2.2.1 (frame s+word 24) 8
  rw [w0] at wa0
  have st1 := h.stable.word (p:=frame s+24) (v:=p) (fun x hx => Or.inl (Or.inl (scratch24 s x hx)))
  have im1 := loaded e st1
  have w1 := (e.scratch 32 (by decide)).2
  have wa1 := st1.2.2.1 (frame s+word 32) 8
  rw [w1] at wa1
  have st2 := st1.word (p:=frame s+32) (v:=(word n)) (fun x hx => Or.inl (Or.inl (scratch32 s x hx)))
  have im2 := loaded e st2
  have w2 := (e.scratch 40 (by decide)).2
  have wa2 := st2.2.2.1 (frame s+word 40) 8
  rw [w2] at wa2
  have st3 := st2.word (p:=frame s+40) (v:=d) (fun x hx => Or.inl (Or.inl (scratch40 s x hx)))
  have im3 := loaded e st3
  simp [word] at im1 im2 im3 wa0 wa1 wa2
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ptr num inc desc
  apply execute (xs:=sendPath)
  simp only [AtClose]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,noneSocket,
    sendPath,sendTrace,api,resume,ip,live,
    stk,mem,ptr,num,inc,desc,
    im,stash,tp,vec,al,wa0,
    im1,wa1,im2,wa2,im3]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j lo hi
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert lo hi;decide
    simp [RegFile.write,g30,reg j lo hi]

end Libp2p.ShellClose.ARM64.Windows
