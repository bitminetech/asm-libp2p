import Proofs.ShellListenARM64WindowsBranches
namespace Libp2p.ShellListen.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}


variable {fd retVal : Word}

theorem sign (x : Word) :
    ((VarintLength.ARM64.compareFlags x 0#64).n !=
      (VarintLength.ARM64.compareFlags x 0#64).v) = decide (2^63 ≤ x.toNat) := by
  have cancel (a b : Bool) : (a != (b != a)) = b := by cases a <;> cases b <;> rfl
  unfold VarintLength.ARM64.compareFlags AddWithCarry64
  simp only [cancel,ite_true,BitVec.zeroExtend]
  rw [← BitVec.add_assoc]
  change (0#65 + x.signExtend 65).msb = _
  rw [BitVec.zero_add,BitVec.msb_signExtend]
  change x.msb = _
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.msb_eq_true_iff_two_mul_ge,decide_eq_true_eq]
  omega
theorem openedStep
    (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 96 m v) (c : cursor s q v)
    (dom : v.readReg64 (.gpr 22) = family .windows q) (value : m.read64 (frame s+96) = fd) :
    ∃ u, Single b v (openedTrace b s) u ∧
      StateAt b s (if 2^63 ≤ fd.toNat then 320 else 108) m u ∧ cursor s q u ∧ u.readReg64 (.gpr 22) = family .windows q ∧ u.readReg64 .x0 = fd := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec dom value ct ev nv
  have rd := safe.2.1 _ _ ((e.scratch 96 (by decide)).1)
  simp [word,BitVec.ofNat_eq_ofNat] at rd value
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  apply execute (xs:=openedPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    openedPath,openedTrace,ip,live,stk,mem,
    im,tp,vec,dom,value,ct,
    ev,nv,sign,rd,al]
  all_goals by_cases cond : 2^63 ≤ fd.toNat <;> simp [cond,word,BitVec.add_assoc,RegFile.write,ip,live,stk,mem,im,tp,vec,dom,value,ct,ev,nv,sign,rd,al]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g0,reg j hj]
theorem openFailedStep
    (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 320 m v) (c : cursor s q v) (value : v.readReg64 .x0 = fd) :
    ∃ u, Single b v (openFailedTrace b s) u ∧
      StateAt b s 344 m u ∧ cursor s q u ∧ u.readReg64 (.gpr 23) = -fd := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec value ct ev nv
  apply execute (xs:=openFailedPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    openFailedPath,openFailedTrace,ip,live,stk,mem,
    im,tp,vec,value,ct,ev,
    nv]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g23 : j ≠ 23#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g23,reg j hj]

def failed (retVal : Word) := retVal.setWidth 32 ≠ 0

theorem bindSocketTestStep
    (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 216 m v) (c : cursor s q v) (token : v.readReg64 (.gpr 24) = fd) (value : v.readReg64 .x0 = retVal) :
    ∃ u, Single b v (bindSocketTestTrace b s) u ∧
      StateAt b s (if retVal.setWidth 32 ≠ 0 then 328 else 224) m u ∧ cursor s q u ∧ u.readReg64 (.gpr 24) = fd ∧ u.readReg64 .x0 = retVal := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec token value ct ev nv
  have reduce (x : BitVec 32) : BitVec.setWidth 32 (1#33 + (4294967295#33 + BitVec.setWidth 33 x)) = x := by
    rw [← BitVec.add_assoc,BitVec.setWidth_add _ _ (by decide : 32 ≤ 33)]
    simp
  apply execute (xs:=bindSocketTestPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    bindSocketTestPath,bindSocketTestTrace,ip,live,stk,mem,
    im,tp,vec,token,value,ct,
    ev,nv,AddWithCarry32,BitVec.zeroExtend,reduce]
  all_goals by_cases cond : retVal.setWidth 32 = 0#32 <;> simp [cond,word,BitVec.add_assoc,RegFile.write,ip,live,stk,mem,im,tp,vec,token,value,ct,ev,nv,AddWithCarry32,BitVec.zeroExtend,reduce]
  all_goals exact ⟨reg,vec⟩
theorem listenSocketTestStep
    (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 236 m v) (c : cursor s q v) (token : v.readReg64 (.gpr 24) = fd) (value : v.readReg64 .x0 = retVal) :
    ∃ u, Single b v (listenSocketTestTrace b s) u ∧
      StateAt b s (if retVal.setWidth 32 ≠ 0 then 328 else 244) m u ∧ cursor s q u ∧ u.readReg64 (.gpr 24) = fd ∧ u.readReg64 .x0 = retVal := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec token value ct ev nv
  have reduce (x : BitVec 32) : BitVec.setWidth 32 (1#33 + (4294967295#33 + BitVec.setWidth 33 x)) = x := by
    rw [← BitVec.add_assoc,BitVec.setWidth_add _ _ (by decide : 32 ≤ 33)]
    simp
  apply execute (xs:=listenSocketTestPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    listenSocketTestPath,listenSocketTestTrace,ip,live,stk,mem,
    im,tp,vec,token,value,ct,
    ev,nv,AddWithCarry32,BitVec.zeroExtend,reduce]
  all_goals by_cases cond : retVal.setWidth 32 = 0#32 <;> simp [cond,word,BitVec.add_assoc,RegFile.write,ip,live,stk,mem,im,tp,vec,token,value,ct,ev,nv,AddWithCarry32,BitVec.zeroExtend,reduce]
  all_goals exact ⟨reg,vec⟩
theorem localNameTestStep
    (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 268 m v) (c : cursor s q v) (token : v.readReg64 (.gpr 24) = fd) (value : v.readReg64 .x0 = retVal) :
    ∃ u, Single b v (localNameTestTrace b s) u ∧
      StateAt b s (if retVal.setWidth 32 ≠ 0 then 328 else 276) m u ∧ cursor s q u ∧ u.readReg64 (.gpr 24) = fd ∧ u.readReg64 .x0 = retVal := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec token value ct ev nv
  have reduce (x : BitVec 32) : BitVec.setWidth 32 (1#33 + (4294967295#33 + BitVec.setWidth 33 x)) = x := by
    rw [← BitVec.add_assoc,BitVec.setWidth_add _ _ (by decide : 32 ≤ 33)]
    simp
  apply execute (xs:=localNameTestPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    localNameTestPath,localNameTestTrace,ip,live,stk,mem,
    im,tp,vec,token,value,ct,
    ev,nv,AddWithCarry32,BitVec.zeroExtend,reduce]
  all_goals by_cases cond : retVal.setWidth 32 = 0#32 <;> simp [cond,word,BitVec.add_assoc,RegFile.write,ip,live,stk,mem,im,tp,vec,token,value,ct,ev,nv,AddWithCarry32,BitVec.zeroExtend,reduce]
  all_goals exact ⟨reg,vec⟩

end Libp2p.ShellListen.ARM64.Windows
