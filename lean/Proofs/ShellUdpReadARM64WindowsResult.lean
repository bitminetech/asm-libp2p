import Proofs.ShellUdpReadARM64WindowsPrepare
namespace Libp2p.ShellUdpRead.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}


variable {dest n y : Word}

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
def widenResult (x : Word) := evalBitfield .W64 .SBFM x x 0 31

theorem resultStep
    (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 108 m v) (c : cursor s q v)
    (pointed : v.readReg64 (.gpr 23) = dest) (val : widenResult (v.readReg64 .x0) = y) :
    ∃ u, Single b v (resultTrace b s) u ∧
      StateAt b s (if 2048 < y.toNat then 184 else 120) m u ∧ cursor s q u ∧ u.readReg64 (.gpr 23) = dest ∧ u.readReg64 .x0 = y := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv⟩ := c
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec pointed ct ev nv dv
  unfold widenResult at val
  simp [State.readReg64,RegFile.read,Reg.x0] at val
  have hi : (2048 ≤ y.toNat ∧ y ≠ 2048#64) ↔ 2048 < y.toNat := by
    rw [Ne,← BitVec.toNat_inj]
    simp only [show (2048#64).toNat = 2048 by decide]
    omega
  apply execute (xs:=resultPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    resultPath,resultTrace,ip,live,stk,mem,
    im,tp,vec,pointed,ct,ev,
    nv,dv,val,hi,Nat.not_lt,BitVec.sub_eq_iff_eq_add,
    compare_carry,compare_z]
  all_goals by_cases cond : 2048 < y.toNat <;> simp [cond,word,BitVec.add_assoc,RegFile.write,ip,live,stk,mem,im,tp,vec,pointed,ct,ev,nv,dv,val,hi,Nat.not_lt,BitVec.sub_eq_iff_eq_add,compare_carry,compare_z]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g0,reg j hj]


def callMemory (_s : State) (m : Memory) (_back : Word) :=
  m

theorem addressStep (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 120 m v) (c : cursor s q v)
    (pointed : v.readReg64 (.gpr 23) = dest) (val : v.readReg64 .x0 = n) :
    ∃ u, Single b v (addressTrace b s) u ∧
      u.pc = addressBase b ∧ u.status = .Running ∧ Held s u ∧ u.sp = frame s ∧
      u.readReg64 .lr = b+140 ∧
      cursor s q u ∧ u.readReg64 (.gpr 23) = dest ∧ u.readReg64 (.gpr 24) = n ∧
      u.mem = callMemory s m (b+140) ∧
      u.readReg64 .x0 = desc s ∧
      u.readReg64 .x1 = desc s+128 ∧
      u.readReg64 (.gpr 2) = dest+24 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv,dv⟩ := c
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv dv pointed val
  apply execute (xs:=addressPath)
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    addressPath,addressTrace,ip,live,stk,mem,
    ct,ev,nv,dv,pointed,val,
    im,addressBase,desc,callMemory,BitVec.sub_eq_add_neg,tp,
    vec]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g24 : j ≠ 24#5 := by intro hz;subst j;revert hj;decide
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert hj;decide
    have g1 : j ≠ 1#5 := by intro hz;subst j;revert hj;decide
    have g2 : j ≠ 2#5 := by intro hz;subst j;revert hj;decide
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g24,g0,g1,g2,g30,reg j hj]

theorem testStep
    (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 140 m v) (c : cursor s q v)
    (pointed : v.readReg64 (.gpr 23) = dest) (len : v.readReg64 (.gpr 24) = n) (val : v.readReg64 .x0 = y) :
    ∃ u, Single b v (testTrace b s) u ∧
      StateAt b s (if y = 0#64 then 144 else 184) m u ∧ cursor s q u ∧ u.readReg64 (.gpr 23) = dest ∧ u.readReg64 (.gpr 24) = n := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv⟩ := c
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec pointed len val ct ev nv dv
  apply execute (xs:=testPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    testPath,testTrace,ip,live,stk,mem,
    im,tp,vec,pointed,len,val,
    ct,ev,nv,dv]
  all_goals by_cases cond : y = 0#64 <;> simp [cond,word,BitVec.add_assoc,RegFile.write,ip,live,stk,mem,im,tp,vec,pointed,len,val,ct,ev,nv,dv]
  all_goals exact ⟨reg,vec⟩

end Libp2p.ShellUdpRead.ARM64.Windows
