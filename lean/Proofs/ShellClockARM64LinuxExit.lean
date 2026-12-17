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


theorem err0 (e : Boundary b s) (h : Back b s 0 v)
    (rc : v.readReg64 .x0 = q.first) (branch : ¬(q.first = 0)) :
    ∃ t, Single b v (err0Trace b s) t ∧
      (Preserved s t ∧ t.readReg64 .x0 = 8 ∧ t.mem = v.mem) := by
  obtain ⟨ip,alive,held,stk,safe,ptr⟩ := h
  have im := loaded e safe.st
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128] at reg vec
  obtain ⟨lr,base⟩ := ptr
  try simp [LowZero,ne_eq] at branch
  simp -implicitDefEqProofs [entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1] at ip stk lr base rc
  apply execute (xs:=err0Path)
  try simp [LowZero,ne_eq] at branch
  simp -implicitDefEqProofs [Preserved,Kept,err0Path,err0Trace,LowZero,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
    alive,im,tp,branch,ip,stk,lr,base,rc]
  refine ⟨?_,vec⟩
  intro j lo hi
  have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
  simp [RegFile.write,g0,reg j lo hi]


theorem err1 (e : Boundary b s) (h : Back b s 1 v)
    (rc : v.readReg64 .x0 = q.second) (branch : ¬(q.second = 0)) :
    ∃ t, Single b v (err1Trace b s) t ∧
      (Preserved s t ∧ t.readReg64 .x0 = 8 ∧ t.mem = v.mem) := by
  obtain ⟨ip,alive,held,stk,safe,ptr⟩ := h
  have im := loaded e safe.st
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128] at reg vec
  obtain ⟨lr,base⟩ := ptr
  try simp [LowZero,ne_eq] at branch
  simp -implicitDefEqProofs [entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1] at ip stk lr base rc
  apply execute (xs:=err1Path)
  try simp [LowZero,ne_eq] at branch
  simp -implicitDefEqProofs [Preserved,Kept,err1Path,err1Trace,LowZero,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
    alive,im,tp,branch,ip,stk,lr,base,rc]
  refine ⟨?_,vec⟩
  intro j lo hi
  have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
  simp [RegFile.write,g0,reg j lo hi]


theorem err2 (e : Boundary b s) (h : Back b s 2 v)
    (rc : v.readReg64 .x0 = q.entropy) (branch : ¬(q.entropy = 32)) :
    ∃ t, Single b v (err2Trace b s) t ∧
      (Preserved s t ∧ t.readReg64 .x0 = 8 ∧ t.mem = v.mem) := by
  obtain ⟨ip,alive,held,stk,safe,ptr⟩ := h
  have im := loaded e safe.st
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128] at reg vec
  obtain ⟨lr,base⟩ := ptr
  try simp [LowZero,ne_eq] at branch
  have diff : (q.entropy + 18446744073709551584#64 = 0#64) ↔ q.entropy = 32#64 := by
    have hh := BitVec.add_left_inj (x:=q.entropy) (y:=32#64) (18446744073709551584#64)
    simpa using hh
  simp -implicitDefEqProofs [entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1] at ip stk lr base rc
  apply execute (xs:=err2Path)
  try simp [LowZero,ne_eq] at branch
  simp -implicitDefEqProofs [Preserved,Kept,err2Path,err2Trace,LowZero,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
    alive,im,tp,branch,diff,ip,stk,lr,base,rc]
  refine ⟨?_,vec⟩
  intro j lo hi
  have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
  have g9 : j ≠ 9#5 := by intro hz;subst j;revert lo hi;decide
  simp [RegFile.write,g0,g9,reg j lo hi]


theorem ok (e : Boundary b s) (h : Back b s 2 v)
    (rc : v.readReg64 .x0 = q.entropy) (branch : q.entropy = 32) :
    ∃ t, Single b v (okTrace b s) t ∧
      (Preserved s t ∧ t.readReg64 .x0 = 0 ∧ t.mem = v.mem) := by
  obtain ⟨ip,alive,held,stk,safe,ptr⟩ := h
  have im := loaded e safe.st
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128] at reg vec
  obtain ⟨lr,base⟩ := ptr
  try simp [LowZero,ne_eq] at branch
  have diff : (q.entropy + 18446744073709551584#64 = 0#64) ↔ q.entropy = 32#64 := by
    have hh := BitVec.add_left_inj (x:=q.entropy) (y:=32#64) (18446744073709551584#64)
    simpa using hh
  simp -implicitDefEqProofs [entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1] at ip stk lr base rc
  apply execute (xs:=okPath)
  try simp [LowZero,ne_eq] at branch
  simp -implicitDefEqProofs [Preserved,Kept,okPath,okTrace,LowZero,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
    alive,im,tp,branch,diff,ip,stk,lr,base,rc]
  refine ⟨?_,vec⟩
  intro j lo hi
  have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
  have g9 : j ≠ 9#5 := by intro hz;subst j;revert lo hi;decide
  simp [RegFile.write,g0,g9,reg j lo hi]

end Libp2p.ShellClock.ARM64.Linux
