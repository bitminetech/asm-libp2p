import Proofs.ShellCloseARM64WindowsControl
namespace Libp2p.ShellClose.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


def Header (s : State) (m : Memory) :=
  m.read64 (context s+8) = word (capacity s) ∧ m.read64 (context s+24) = stride s ∧
  m.read64 (context s+88) = entries s

theorem aligned (e : Boundary b s) : (frame s).toNat % 16 = 0 := by
  have := e.stackAlignment
  have := e.stackExtent
  simp [frame,BitVec.toNat_sub]
  omega

theorem switchStep {old : Memory} (e : Boundary b s) (h : Good s old m)
    (state : StateAt b s 120 m v)
    (inc : v.readReg64 (.gpr 4) = 0) (header : Header s m) :
    ∃ u, Single b v (switchTrace b s) u ∧
      StateAt b s 32 m u ∧
      cursor (capacity s) (context s+entries s) (stride s) u := by
  obtain ⟨ip,live,stk,held,mem⟩ := state
  have im := loaded e h.stable
  have ctx := h.save.1
  have rd := h.stable.2.1 _ _ (e.scratch 16 (by decide)).1
  simp [word] at rd
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  obtain ⟨cap,step,ofs⟩ := header
  have r8 := h.stable.2.1 _ _ (e.read 8 (by have := e.header;omega))
  simp [word] at r8
  have r24 := h.stable.2.1 _ _ (e.read 24 (by have := e.header;omega))
  simp [word] at r24
  have r88 := h.stable.2.1 _ _ (e.read 88 (by have := e.header;omega))
  simp [word] at r88
  simp [word] at ctx cap step ofs
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec inc
  apply execute (xs:=switchPath)
  simp only [StateAt]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,noneSocket,
    switchPath,switchTrace,ip,live,stk,mem,
    ctx,rd,inc,im,tp,vec,
    al,r8,r24,r88,cap,step,
    ofs,cursor]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j lo hi
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
    have g4 : j ≠ 4#5 := by intro hz;subst j;revert lo hi;decide
    have g6 : j ≠ 6#5 := by intro hz;subst j;revert lo hi;decide
    have g7 : j ≠ 7#5 := by intro hz;subst j;revert lo hi;decide
    simp [RegFile.write,g0,g4,g6,g7,reg j lo hi]

theorem doneStep {old : Memory} (e : Boundary b s) (h : Good s old m)
    (state : StateAt b s 120 m v)
    (inc : v.readReg64 (.gpr 4) = stride s)  :
    ∃ u, Single b v (doneTrace b s) u ∧
      StateAt b s 148 m u ∧
      u.readReg64 .x0 = context s := by
  obtain ⟨ip,live,stk,held,mem⟩ := state
  have im := loaded e h.stable
  have ctx := h.save.1
  have rd := h.stable.2.1 _ _ (e.scratch 16 (by decide)).1
  simp [word] at rd
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  have ne : stride s ≠ 0#64 := by intro eq; have := e.step.1; simp [eq] at this
  simp [word] at ctx
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec inc
  apply execute (xs:=donePath)
  simp only [StateAt]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,noneSocket,
    donePath,doneTrace,ip,live,stk,mem,
    ctx,rd,inc,im,tp,vec,
    al,ne]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j lo hi
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
    simp [RegFile.write,g0,reg j lo hi]

end Libp2p.ShellClose.ARM64.Windows
