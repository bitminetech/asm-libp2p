import Proofs.ShellClockARM64MacOSGo0
namespace Libp2p.ShellClock.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory} {q : Samples}

private theorem imm17 : ((51712#64 &&& 18446744069414649855#64) ||| 999948288#64) = 1000000000#64 := by decide +kernel

private theorem const17 (s : State) (b : Word) :
    scalar b (scalar b s 16) 17 =
    ((scalar b s 16).writeReg64 (.gpr 9) 1000000000#64).setPC (b+72) := by
  simp [scalar,r64,State.readReg64,State.setPC,RegFile.read,RegFile.write,State.writeReg64,address]

theorem go2 (e : Boundary b s) (h : Back b s 1 v)
    (rc : v.readReg64 .x0 = q.second) (branch : q.second ≠ 0)
     :
    ∃ u, Single b v (go2Trace b s) u ∧
      (Dispatch b s 2 u ∧ u.mem = (v.mem.write64 (entry s+48) (darwinUnix q.second))) := by
  obtain ⟨ip,alive,held,stk,safe,ptr⟩ := h
  have im := loaded e safe.st
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128] at reg vec
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (geometry e)
  try simp [LowZero,ne_eq] at branch
  have spill := safe.spill e
  have sr := safe.st.2.1 _ _ (e.stack 16 (by decide)).1
  have h48 := safe.write 48 (by decide) (darwinUnix q.second)
  have im48 := loaded e h48.st
  have w48 := (safe.st.2.2.1 (entry s+word 48) 8).trans (e.write 48 (by decide))
  simp -implicitDefEqProofs [entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved] at ip stk al rc spill sr im48 w48
  apply execute (xs:=go2Path)
  try simp [LowZero,ne_eq] at branch
  simp only [dispatch_iff,arg2]
  simp only [go2Path,Located,trace,roll,fin14,fin15,fin16,fin17,fin18,fin19,fin20,fin21,fin22]
  simp only [↓const17]
  simp -implicitDefEqProofs [↓imm17,go2Path,go2Trace,LowZero,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved,
    alive,im,tp,branch,ip,stk,al,rc,spill,sr,im48,w48]
  refine ⟨?_,vec⟩
  intro j lo hi
  have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
  have g1 : j ≠ 1#5 := by intro hz;subst j;revert lo hi;decide
  have g6 : j ≠ 6#5 := by intro hz;subst j;revert lo hi;decide
  have g9 : j ≠ 9#5 := by intro hz;subst j;revert lo hi;decide
  have g30 : j ≠ 30#5 := by intro hz;subst j;revert lo hi;decide
  simp [RegFile.write,g0,g1,g6,g9,g30,reg j lo hi]

end Libp2p.ShellClock.ARM64.MacOS
