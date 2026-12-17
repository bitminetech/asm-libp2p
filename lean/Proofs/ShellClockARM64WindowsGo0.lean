import Proofs.ShellClockCounter
import Proofs.ShellClockARM64WindowsNative
namespace Libp2p.ShellClock.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory} {q : Samples}

theorem dispatch_iff {j : Nat} : Dispatch b s j u ↔
    u.pc = origin b j ∧ u.status = .Running ∧ Retained s u ∧
    u.sp = frame s ∧ args s u j ∧ (u.readReg64 .lr = resume b j) := by
  exact ⟨fun d => ⟨d.ip,d.run,d.held,d.stk,d.inputs,d.back⟩,
    fun d => ⟨d.1,d.2.1,d.2.2.1,d.2.2.2.1,d.2.2.2.2.1,d.2.2.2.2.2⟩⟩

theorem arg0 (s u : State) : args s u 0 ↔ u.readReg64 .x0 = (entry s+8) := Iff.rfl
theorem arg1 (s u : State) : args s u 1 ↔ u.readReg64 .x0 = (entry s+16) := Iff.rfl
theorem arg2 (s u : State) : args s u 2 ↔ u.readReg64 .x0 = (entry s+8) := Iff.rfl
theorem arg3 (s u : State) : args s u 3 ↔ u.readReg64 .x0 = 0 ∧ u.readReg64 .x1 = (entry s+8) ∧ u.readReg64 (.gpr 2) = 32 ∧ u.readReg64 (.gpr 3) = 2 := Iff.rfl

theorem go0 (e : Boundary b s) :
    ∃ u, Single b s (go0Trace b s) u ∧
      (Dispatch b s 0 u ∧ u.mem = initial s) := by
  have im := loaded e (beginSafe s).st
  have al := PeerEvict.ARM64.spAlignedOf s e.stackAlignment
  have al2 := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (geometry e)
  have im0 := loaded e (widen (pairOK s) fun _ d => .inl d)
  have w0 := (e.stack 0 (by decide)).2
  have w8 := (e.stack 8 (by decide)).2
  have w16 := ((pairOK s).2.2.1 (frame s+word 16) 8).trans (e.stack 16 (by decide)).2
  simp -implicitDefEqProofs [entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved] at im w0 w8 w16 al al2 im0
  apply execute (xs:=go0Path)
  simp only [dispatch_iff,arg0]
  simp -implicitDefEqProofs [go0Path,go0Trace,LowZero,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved,
    e.start,e.running,e.code,im,w0,w8,w16,al,al2,im0]
  intro j lo hi
  have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
  have g29 : j ≠ 29#5 := by intro hz;subst j;revert lo hi;decide
  have g30 : j ≠ 30#5 := by intro hz;subst j;revert lo hi;decide
  simp [RegFile.write,g0,g29,g30]

end Libp2p.ShellClock.ARM64.Windows
