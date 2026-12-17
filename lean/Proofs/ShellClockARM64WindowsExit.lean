import Proofs.ShellClockARM64WindowsGo0
namespace Libp2p.ShellClock.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory} {q : Samples}


theorem err0 (e : Boundary b s) (h : Back b s 0 v)
    (rc : v.readReg64 .x0 = q.first) (branch : ¬(¬LowZero q.first)) :
    ∃ t, Single b v (err0Trace b s) t ∧
      (Preserved s t ∧ t.readReg64 .x0 = 8 ∧ t.mem = v.mem) := by
  obtain ⟨ip,alive,held,stk,safe,ptr⟩ := h
  have im := loaded e safe.st
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128] at reg vec
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (geometry e)
  try simp [LowZero,ne_eq] at branch
  have r0 := safe.st.2.1 _ _ (e.stack 0 (by decide)).1
  have r1 := safe.st.2.1 _ _ (e.stack 8 (by decide)).1
  have fp := (safe.stack e 0 (by decide)).trans (by simpa [word] using (savedOK s).1)
  have lr := (safe.stack e 8 (by decide)).trans (savedOK s).2.1
  simp -implicitDefEqProofs [entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved] at ip stk al rc r0 r1 fp lr
  apply execute (xs:=err0Path)
  try simp [LowZero,ne_eq] at branch
  simp -implicitDefEqProofs [Preserved,Kept,err0Path,err0Trace,LowZero,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved,
    alive,im,tp,branch,ip,stk,al,rc,r0,r1,fp,lr]
  refine ⟨?_,vec⟩
  intro i lo hi
  by_cases h29 : i = 29#5
  · subst i; simp
  have lt : i.toNat ≤ 28 := by
    have ne : i.toNat ≠ 29 := by
      intro eq
      exact h29 (BitVec.eq_of_toNat_eq eq)
    omega
  have h30 : i ≠ 30#5 := by intro hz;subst i;revert hi;decide
  have h0 : i ≠ 0#5 := by intro hz;subst i;revert lo;decide
  simp [RegFile.write,h29,h30,h0,reg i lo lt]




theorem err1 (e : Boundary b s) (h : Back b s 1 v)
    (rc : v.readReg64 .x0 = q.second) (branch : ¬(¬LowZero q.second)) :
    ∃ t, Single b v (err1Trace b s) t ∧
      (Preserved s t ∧ t.readReg64 .x0 = 8 ∧ t.mem = v.mem) := by
  obtain ⟨ip,alive,held,stk,safe,ptr⟩ := h
  have im := loaded e safe.st
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128] at reg vec
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (geometry e)
  try simp [LowZero,ne_eq] at branch
  have r0 := safe.st.2.1 _ _ (e.stack 0 (by decide)).1
  have r1 := safe.st.2.1 _ _ (e.stack 8 (by decide)).1
  have fp := (safe.stack e 0 (by decide)).trans (by simpa [word] using (savedOK s).1)
  have lr := (safe.stack e 8 (by decide)).trans (savedOK s).2.1
  simp -implicitDefEqProofs [entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved] at ip stk al rc r0 r1 fp lr
  apply execute (xs:=err1Path)
  try simp [LowZero,ne_eq] at branch
  simp -implicitDefEqProofs [Preserved,Kept,err1Path,err1Trace,LowZero,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved,
    alive,im,tp,branch,ip,stk,al,rc,r0,r1,fp,lr]
  refine ⟨?_,vec⟩
  intro i lo hi
  by_cases h29 : i = 29#5
  · subst i; simp
  have lt : i.toNat ≤ 28 := by
    have ne : i.toNat ≠ 29 := by
      intro eq
      exact h29 (BitVec.eq_of_toNat_eq eq)
    omega
  have h30 : i ≠ 30#5 := by intro hz;subst i;revert hi;decide
  have h0 : i ≠ 0#5 := by intro hz;subst i;revert lo;decide
  simp [RegFile.write,h29,h30,h0,reg i lo lt]




theorem err3 (e : Boundary b s) (h : Back b s 3 v)
    (rc : v.readReg64 .x0 = q.entropy) (branch : ¬(LowZero q.entropy)) :
    ∃ t, Single b v (err3Trace b s) t ∧
      (Preserved s t ∧ t.readReg64 .x0 = 8 ∧ t.mem = v.mem) := by
  obtain ⟨ip,alive,held,stk,safe,ptr⟩ := h
  have im := loaded e safe.st
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128] at reg vec
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (geometry e)
  try simp [LowZero,ne_eq] at branch
  have r0 := safe.st.2.1 _ _ (e.stack 0 (by decide)).1
  have r1 := safe.st.2.1 _ _ (e.stack 8 (by decide)).1
  have fp := (safe.stack e 0 (by decide)).trans (by simpa [word] using (savedOK s).1)
  have lr := (safe.stack e 8 (by decide)).trans (savedOK s).2.1
  simp -implicitDefEqProofs [entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved] at ip stk al rc r0 r1 fp lr
  apply execute (xs:=err3Path)
  try simp [LowZero,ne_eq] at branch
  simp -implicitDefEqProofs [Preserved,Kept,err3Path,err3Trace,LowZero,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved,
    alive,im,tp,branch,ip,stk,al,rc,r0,r1,fp,lr]
  refine ⟨?_,vec⟩
  intro i lo hi
  by_cases h29 : i = 29#5
  · subst i; simp
  have lt : i.toNat ≤ 28 := by
    have ne : i.toNat ≠ 29 := by
      intro eq
      exact h29 (BitVec.eq_of_toNat_eq eq)
    omega
  have h30 : i ≠ 30#5 := by intro hz;subst i;revert hi;decide
  have h0 : i ≠ 0#5 := by intro hz;subst i;revert lo;decide
  simp [RegFile.write,h29,h30,h0,reg i lo lt]




theorem ok (e : Boundary b s) (h : Back b s 3 v)
    (rc : v.readReg64 .x0 = q.entropy) (branch : LowZero q.entropy) :
    ∃ t, Single b v (okTrace b s) t ∧
      (Preserved s t ∧ t.readReg64 .x0 = 0 ∧ t.mem = v.mem) := by
  obtain ⟨ip,alive,held,stk,safe,ptr⟩ := h
  have im := loaded e safe.st
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128] at reg vec
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (geometry e)
  try simp [LowZero,ne_eq] at branch
  have r0 := safe.st.2.1 _ _ (e.stack 0 (by decide)).1
  have r1 := safe.st.2.1 _ _ (e.stack 8 (by decide)).1
  have fp := (safe.stack e 0 (by decide)).trans (by simpa [word] using (savedOK s).1)
  have lr := (safe.stack e 8 (by decide)).trans (savedOK s).2.1
  simp -implicitDefEqProofs [entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved] at ip stk al rc r0 r1 fp lr
  apply execute (xs:=okPath)
  try simp [LowZero,ne_eq] at branch
  simp -implicitDefEqProofs [Preserved,Kept,okPath,okTrace,LowZero,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved,
    alive,im,tp,branch,ip,stk,al,rc,r0,r1,fp,lr]
  refine ⟨?_,vec⟩
  intro i lo hi
  by_cases h29 : i = 29#5
  · subst i; simp
  have lt : i.toNat ≤ 28 := by
    have ne : i.toNat ≠ 29 := by
      intro eq
      exact h29 (BitVec.eq_of_toNat_eq eq)
    omega
  have h30 : i ≠ 30#5 := by intro hz;subst i;revert hi;decide
  have h0 : i ≠ 0#5 := by intro hz;subst i;revert lo;decide
  simp [RegFile.write,h29,h30,h0,reg i lo lt]

end Libp2p.ShellClock.ARM64.Windows
