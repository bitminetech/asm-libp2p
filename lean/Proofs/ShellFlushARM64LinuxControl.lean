import Proofs.ShellFlushARM64LinuxStart
namespace Libp2p.ShellFlush.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : ShellConnEvent.Request} {l : ShellDrop.Lease}

open VarintLength.ARM64 (compareFlags compare_carry)

theorem compare_z (a b : BitVec 64) : (compareFlags a b).z = (a == b) := by
  have result : (AddWithCarry64 a (~~~b) true).1 = a - b := by
    change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
    rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
    change 1#64 + (~~~b + a) = _
    rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
      BitVec.add_comm, ← BitVec.sub_eq_add_neg]
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  rw [result]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]
theorem cmn_z (a b : Word) : (AddWithCarry64 a b false).2.z = (a + b == 0#64) := by
  have result : (AddWithCarry64 a b false).1 = a + b := by
    change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
    rw [BitVec.zero_add,BitVec.setWidth_add _ _ (by decide)]
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
    exact BitVec.add_comm _ _
  change ((AddWithCarry64 a b false).1 == 0#64) = _
  rw [result]

variable {n d x y : Word}

theorem compactStep
    (e : Boundary b s q l) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 140 m v) (c : cursor s n d x v) :
    ∃ u, Single b v (compactTrace b s) u ∧
      StateAt b s (if n = 0#64 then 256 else 144) m u ∧ cursor s n d x u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec  ct ev nv dv err
  apply execute (xs:=compactPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    compactPath,compactTrace,ip,live,stk,mem,
    im,tp,vec,ct,ev,nv,
    dv,err,BitVec.sub_eq_iff_eq_add,compare_z,compare_carry,cmn_z]
  all_goals by_cases cond : n = 0#64 <;> simp [cond,word,BitVec.add_assoc,RegFile.write,ip,live,stk,mem,im,tp,vec,ct,ev,nv,dv,err,BitVec.sub_eq_iff_eq_add,compare_z,compare_carry,cmn_z]

  all_goals exact ⟨reg,vec⟩

theorem normalStep
    (e : Boundary b s q l) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 216 m v) (c : cursor s n d x v) :
    ∃ u, Single b v (normalTrace b s) u ∧
      StateAt b s (if x = 0#64 then 256 else 220) m u ∧ cursor s n d x u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec  ct ev nv dv err
  apply execute (xs:=normalPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    normalPath,normalTrace,ip,live,stk,mem,
    im,tp,vec,ct,ev,nv,
    dv,err,BitVec.sub_eq_iff_eq_add,compare_z,compare_carry,cmn_z]
  all_goals by_cases cond : x = 0#64 <;> simp [cond,word,BitVec.add_assoc,RegFile.write,ip,live,stk,mem,im,tp,vec,ct,ev,nv,dv,err,BitVec.sub_eq_iff_eq_add,compare_z,compare_carry,cmn_z]

  all_goals exact ⟨reg,vec⟩

theorem skipStep
    (e : Boundary b s q l) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 220 m v) (c : cursor s n d x v) :
    ∃ u, Single b v (skipTrace b s) u ∧
      StateAt b s 232 m u ∧ cursor s n d x u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec  ct ev nv dv err
  apply execute (xs:=skipPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    skipPath,skipTrace,ip,live,stk,mem,
    im,tp,vec,ct,ev,nv,
    dv,err,BitVec.sub_eq_iff_eq_add,compare_z,compare_carry,cmn_z]

  all_goals exact ⟨reg,vec⟩

theorem failedStep
    (e : Boundary b s q l) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 224 m v) (c : cursor s n d x v) (rc : v.readReg64 .x0 = y) :
    ∃ u, Single b v (failedTrace b s) u ∧
      StateAt b s (if n = 0#64 then 232 else 184) m u ∧ cursor s n d (-y) u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec rc ct ev nv dv err
  apply execute (xs:=failedPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    failedPath,failedTrace,ip,live,stk,mem,
    im,tp,vec,rc,ct,ev,
    nv,dv,err,BitVec.sub_eq_iff_eq_add,compare_z,compare_carry,
    cmn_z]
  all_goals by_cases cond : n = 0#64 <;> simp [cond,word,BitVec.add_assoc,RegFile.write,ip,live,stk,mem,im,tp,vec,rc,ct,ev,nv,dv,err,BitVec.sub_eq_iff_eq_add,compare_z,compare_carry,cmn_z]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g23 : j ≠ 23#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g23,reg j hj]

theorem replyStep
    (e : Boundary b s q l) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 108 m v) (c : cursor s n d x v) (rc : v.readReg64 .x0 = y) :
    ∃ u, Single b v (replyTrace b s) u ∧
      StateAt b s (if y = 18446744073709551605#64 then 140 else 116) m u ∧ cursor s n d x u ∧ u.readReg64 .x0 = y := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec rc ct ev nv dv err
  have cmp : y+11#64 = 0#64 ↔ y = 18446744073709551605#64 := by
    rw [← BitVec.eq_sub_iff_add_eq]
    rfl
  apply execute (xs:=replyPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    replyPath,replyTrace,ip,live,stk,mem,
    im,tp,vec,rc,ct,ev,
    nv,dv,err,BitVec.sub_eq_iff_eq_add,compare_z,compare_carry,
    cmn_z,cmp]
  all_goals by_cases cond : y = 18446744073709551605#64 <;> simp [cond,word,BitVec.add_assoc,RegFile.write,ip,live,stk,mem,im,tp,vec,rc,ct,ev,nv,dv,err,BitVec.sub_eq_iff_eq_add,compare_z,compare_carry,cmn_z,cmp]

  all_goals exact ⟨reg,vec⟩

theorem zeroStep
    (e : Boundary b s q l) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 116 m v) (c : cursor s n d x v) (rc : v.readReg64 .x0 = y) :
    ∃ u, Single b v (zeroTrace b s) u ∧
      StateAt b s (if y = 0#64 then 140 else 120) m u ∧ cursor s n d x u ∧ u.readReg64 .x0 = y := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec rc ct ev nv dv err
  apply execute (xs:=zeroPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    zeroPath,zeroTrace,ip,live,stk,mem,
    im,tp,vec,rc,ct,ev,
    nv,dv,err,BitVec.sub_eq_iff_eq_add,compare_z,compare_carry,
    cmn_z]
  all_goals by_cases cond : y = 0#64 <;> simp [cond,word,BitVec.add_assoc,RegFile.write,ip,live,stk,mem,im,tp,vec,rc,ct,ev,nv,dv,err,BitVec.sub_eq_iff_eq_add,compare_z,compare_carry,cmn_z]

  all_goals exact ⟨reg,vec⟩

theorem testStep
    (e : Boundary b s q l) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 120 m v) (c : cursor s n d x v) (rc : v.readReg64 .x0 = y) :
    ∃ u, Single b v (testTrace b s) u ∧
      StateAt b s (if d.toNat < y.toNat then 224 else 128) m u ∧ cursor s n d x u ∧ u.readReg64 .x0 = y := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec rc ct ev nv dv err
  have gt : (d.toNat ≤ y.toNat ∧ ¬y = d) ↔ d.toNat < y.toNat := by
    rw [← BitVec.toNat_inj];omega
  apply execute (xs:=testPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    testPath,testTrace,ip,live,stk,mem,
    im,tp,vec,rc,ct,ev,
    nv,dv,err,BitVec.sub_eq_iff_eq_add,compare_z,compare_carry,
    cmn_z,gt]
  all_goals by_cases cond : d.toNat < y.toNat <;> simp [cond,word,BitVec.add_assoc,RegFile.write,ip,live,stk,mem,im,tp,vec,rc,ct,ev,nv,dv,err,BitVec.sub_eq_iff_eq_add,compare_z,compare_carry,cmn_z,gt]

  all_goals exact ⟨reg,vec⟩

theorem creditStep
    (e : Boundary b s q l) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 128 m v) (c : cursor s n d x v) (rc : v.readReg64 .x0 = y) :
    ∃ u, Single b v (creditTrace b s) u ∧
      StateAt b s (if n+y = d then 140 else 72) m u ∧ cursor s (n+y) d x u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec rc ct ev nv dv err
  apply execute (xs:=creditPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    creditPath,creditTrace,ip,live,stk,mem,
    im,tp,vec,rc,ct,ev,
    nv,dv,err,BitVec.sub_eq_iff_eq_add,compare_z,compare_carry,
    cmn_z]
  all_goals by_cases cond : n+y = d <;> simp [cond,word,BitVec.add_assoc,RegFile.write,ip,live,stk,mem,im,tp,vec,rc,ct,ev,nv,dv,err,BitVec.sub_eq_iff_eq_add,compare_z,compare_carry,cmn_z]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g21 : j ≠ 21#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g21,reg j hj]

end Libp2p.ShellFlush.ARM64.Linux
