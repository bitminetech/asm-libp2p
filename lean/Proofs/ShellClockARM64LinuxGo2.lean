import Proofs.ShellClockARM64LinuxGo0
namespace Libp2p.ShellClock.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory} {q : Samples}

theorem go2 (e : Boundary b s) (h : Back b s 1 v)
    (rc : v.readReg64 .x0 = q.second) (branch : q.second = 0)
    (v8 : v.mem.read64 (entry s+8) = q.realtime)  :
    ∃ u, Single b v (go2Trace b s) u ∧
      (Dispatch b s 2 u ∧ u.mem = (v.mem.write64 (entry s+48) (q.realtime))) := by
  obtain ⟨ip,alive,held,stk,safe,ptr⟩ := h
  have im := loaded e safe.st
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128] at reg vec
  obtain ⟨lr,base⟩ := ptr
  try simp [LowZero,ne_eq] at branch
  have r8 := safe.st.2.1 _ _ (e.read 8 (by decide))
  have h48 := safe.write 48 (by decide) (q.realtime)
  have im48 := loaded e h48.st
  have w48 := (safe.st.2.2.1 (entry s+word 48) 8).trans (e.write 48 (by decide))
  simp -implicitDefEqProofs [entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1] at ip stk lr base rc r8 v8 im48 w48
  apply execute (xs:=go2Path)
  try simp [LowZero,ne_eq] at branch
  simp only [dispatch_iff,arg2]
  simp -implicitDefEqProofs [go2Path,go2Trace,LowZero,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
    alive,im,tp,branch,ip,stk,lr,base,rc,r8,v8,im48,w48]
  refine ⟨?_,vec⟩
  intro j lo hi
  have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
  have g1 : j ≠ 1#5 := by intro hz;subst j;revert lo hi;decide
  have g2 : j ≠ 2#5 := by intro hz;subst j;revert lo hi;decide
  have g8 : j ≠ 8#5 := by intro hz;subst j;revert lo hi;decide
  have g9 : j ≠ 9#5 := by intro hz;subst j;revert lo hi;decide
  simp [RegFile.write,g0,g1,g2,g8,g9,reg j lo hi]

end Libp2p.ShellClock.ARM64.Linux
