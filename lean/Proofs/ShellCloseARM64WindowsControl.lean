import Proofs.ShellCloseARM64WindowsScan
namespace Libp2p.ShellClose.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


theorem counter (n : Nat) (h : n+1 ≤ 65536) :
    word (n+1) - 1 = word n ∧ (word n = 0 ↔ n = 0) := by
  constructor
  · simp [word,BitVec.ofNat_add,BitVec.add_sub_cancel]
  · constructor
    · intro eq
      have hz := congrArg BitVec.toNat eq
      simp [word] at hz
      omega
    · rintro rfl
      rfl

theorem checkStep {p d : Word} {n : Nat} {old : Memory}
    (e : Boundary b s) (h : Good s old m)
    (state : StateAt b s 76 m v) (cur : cursor n p d v)
    (fd : Word) (desc : v.readReg64 .x0 = fd) :
    ∃ u, Single b v (checkTrace b s) u ∧
      StateAt b s (if fd = noneSocket then 112 else 84) m u ∧
      cursor n p d u ∧ u.readReg64 .x0 = fd := by
  obtain ⟨ip,live,stk,held,mem⟩ := state
  obtain ⟨ptr,num,inc⟩ := cur
  have im := loaded e h.stable
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ptr num inc desc
  have cmp : fd+1#64 = 0#64 ↔ fd = 18446744073709551615#64 := by
    rw [← BitVec.eq_sub_iff_add_eq]
    rfl
  apply execute (xs:=checkPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,noneSocket,
    checkPath,checkTrace,ip,live,stk,mem,
    ptr,num,inc,im,tp,vec,
    desc,cmp]
  all_goals by_cases choice : fd = 18446744073709551615#64 <;> simp [choice,word,BitVec.add_assoc]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j lo hi
    have g5 : j ≠ 5#5 := by intro hz;subst j;revert lo hi;decide
    simp [RegFile.write,g5,reg j lo hi]

theorem tickStep {p d : Word} {n : Nat} {old : Memory}
    (e : Boundary b s) (h : Good s old m)
    (state : StateAt b s 112 m v) (cur : cursor (n+1) p d v)
    (bound : n+1 ≤ 65536)  :
    ∃ u, Single b v (tickTrace b s) u ∧
      StateAt b s (if n = 0 then 120 else 32) m u ∧
      cursor n p d u := by
  obtain ⟨ip,live,stk,held,mem⟩ := state
  obtain ⟨ptr,num,inc⟩ := cur
  have im := loaded e h.stable
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ptr num inc
  obtain ⟨dec,eq⟩ := counter n bound
  simp [word,BitVec.ofNat_add] at dec eq num
  apply execute (xs:=tickPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,noneSocket,
    tickPath,tickTrace,ip,live,stk,mem,
    ptr,num,inc,im,tp,vec,
    dec,eq,BitVec.ofNat_add]
  all_goals by_cases choice : n = 0 <;> simp [choice,word,BitVec.add_assoc]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j lo hi
    have g7 : j ≠ 7#5 := by intro hz;subst j;revert lo hi;decide
    simp [RegFile.write,g7,reg j lo hi]

end Libp2p.ShellClose.ARM64.Windows
