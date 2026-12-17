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

theorem go1 (e : Boundary b s) (h : Back b s 0 v)
    (rc : v.readReg64 .x0 = q.first) (branch : q.first ≠ 0)
     :
    ∃ u, Single b v (go1Trace b s) u ∧
      (Dispatch b s 1 u ∧ u.mem = ((v.mem.write64 (entry s+40) (darwinUs q.first)).write64 (entry s) ((darwinUs q.first)/1000))) := by
  obtain ⟨ip,alive,held,stk,safe,ptr⟩ := h
  have im := loaded e safe.st
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128] at reg vec
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (geometry e)
  try simp [LowZero,ne_eq] at branch
  have spill := safe.spill e
  have sr := safe.st.2.1 _ _ (e.stack 16 (by decide)).1
  have h40 := safe.write 40 (by decide) (darwinUs q.first)
  have im40 := loaded e h40.st
  have w40 := (safe.st.2.2.1 (entry s+word 40) 8).trans (e.write 40 (by decide))
  have h0 := h40.write 0 (by decide) ((darwinUs q.first)/1000)
  have im0 := loaded e h0.st
  have w0 := (h40.st.2.2.1 (entry s+word 0) 8).trans (e.write 0 (by decide))
  simp -implicitDefEqProofs [entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved] at ip stk al rc spill sr im40 w40 im0 w0
  apply execute (xs:=go1Path)
  try simp [LowZero,ne_eq] at branch
  simp only [dispatch_iff,arg1]
  simp -implicitDefEqProofs [go1Path,go1Trace,LowZero,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved,
    alive,im,tp,branch,ip,stk,al,rc,spill,sr,im40,w40,im0,w0]
  refine ⟨?_,vec⟩
  intro j lo hi
  have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
  have g6 : j ≠ 6#5 := by intro hz;subst j;revert lo hi;decide
  have g9 : j ≠ 9#5 := by intro hz;subst j;revert lo hi;decide
  have g30 : j ≠ 30#5 := by intro hz;subst j;revert lo hi;decide
  simp [RegFile.write,g0,g6,g9,g30,reg j lo hi]

end Libp2p.ShellClock.ARM64.MacOS
