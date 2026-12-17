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

private theorem imm9 : ((16960#64 &&& 18446744069414649855#64) ||| 983040#64) = 1000000#64 := by decide +kernel

private theorem const9 (s : State) (b : Word) :
    scalar b (scalar b s 8) 9 =
    ((scalar b s 8).writeReg64 (.gpr 11) 1000000#64).setPC (b+40) := by
  simp [scalar,r64,State.readReg64,State.setPC,RegFile.read,RegFile.write,State.writeReg64,address]

theorem go1 (e : Boundary b s) (h : Back b s 0 v)
    (rc : v.readReg64 .x0 = q.first) (branch : q.first = 0)
    (v8 : v.mem.read64 (entry s+8) = q.sec) (v16 : v.mem.read64 (entry s+16) = q.nano)  :
    ∃ u, Single b v (go1Trace b s) u ∧
      (Dispatch b s 1 u ∧ u.mem = ((v.mem.write64 (entry s+40) (monotonic q.sec q.nano)).write64 (entry s) ((monotonic q.sec q.nano)/1000))) := by
  obtain ⟨ip,alive,held,stk,safe,ptr⟩ := h
  have im := loaded e safe.st
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128] at reg vec
  obtain ⟨lr,base⟩ := ptr
  try simp [LowZero,ne_eq] at branch
  have r8 := safe.st.2.1 _ _ (e.read 8 (by decide))
  have r16 := safe.st.2.1 _ _ (e.read 16 (by decide))
  have h40 := safe.write 40 (by decide) (monotonic q.sec q.nano)
  have im40 := loaded e h40.st
  have w40 := (safe.st.2.2.1 (entry s+word 40) 8).trans (e.write 40 (by decide))
  have h0 := h40.write 0 (by decide) ((monotonic q.sec q.nano)/1000)
  have im0 := loaded e h0.st
  have w0 := (h40.st.2.2.1 (entry s+word 0) 8).trans (e.write 0 (by decide))
  simp -implicitDefEqProofs [entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1] at ip stk lr base rc r8 v8 r16 v16 im40 w40 im0 w0
  apply execute (xs:=go1Path)
  try simp [LowZero,ne_eq] at branch
  simp only [dispatch_iff,arg1]
  simp only [go1Path,Located,trace,roll,fin5,fin6,fin7,fin8,fin9,fin10,fin11,fin12,fin13,fin14,fin15,fin16,fin17,fin18,fin19]
  simp only [↓const9]
  simp -implicitDefEqProofs [↓imm9,go1Path,go1Trace,LowZero,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
    alive,im,tp,branch,ip,stk,lr,base,rc,r8,v8,r16,v16,im40,w40,im0,w0]
  refine ⟨?_,vec⟩
  intro j lo hi
  have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
  have g1 : j ≠ 1#5 := by intro hz;subst j;revert lo hi;decide
  have g8 : j ≠ 8#5 := by intro hz;subst j;revert lo hi;decide
  have g9 : j ≠ 9#5 := by intro hz;subst j;revert lo hi;decide
  have g10 : j ≠ 10#5 := by intro hz;subst j;revert lo hi;decide
  have g11 : j ≠ 11#5 := by intro hz;subst j;revert lo hi;decide
  simp [RegFile.write,g0,g1,g8,g9,g10,g11,reg j lo hi]

end Libp2p.ShellClock.ARM64.Linux
