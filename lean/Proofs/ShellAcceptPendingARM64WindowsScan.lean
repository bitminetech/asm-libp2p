import Proofs.ShellAcceptPendingARM64WindowsStart
namespace Libp2p.ShellAcceptPending.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}


def position (s : State) (q : Request) (j left : Nat) (v : State) :=
  cursor s q v ∧ v.readReg64 (.gpr 23) = events s + word q.cursor ∧
    v.readReg64 (.gpr 22) = slotPtr s j ∧ v.readReg64 (.gpr 24) = word left

theorem eqMinus (x : Word) : x-18446744073709551615#64 = 0#64 ↔ x = ShellAcceptOne.invalid := by
  rw [BitVec.sub_eq_iff_eq_add,BitVec.zero_add]
  rfl

theorem noneWord (x : Word) :
    x+1#64 = 0#64 ↔ x = ShellAcceptOne.invalid := by
  rw [← BitVec.eq_sub_iff_add_eq]
  rfl

theorem initStep
    (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 56 m v) (c : cursor s q v) (off : v.readReg64 (.gpr 10) = word q.offset)
    (cnt : v.readReg64 (.gpr 11) = word q.count) :
    ∃ u, Single b v (initTrace b s) u ∧
      StateAt b s 72 m u ∧ cursor s q u ∧ u.readReg64 (.gpr 23) = events s+word q.cursor ∧ u.readReg64 (.gpr 22) = slotPtr s 0 ∧ u.readReg64 (.gpr 24) = word 16 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec off cnt ct ev nv
  apply execute (xs:=initPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    initPath,initTrace,ip,live,stk,mem,
    im,tp,vec,off,cnt,ct,
    ev,nv,Request.cursor,slotPtr,BitVec.ofNat_add]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g22 : j ≠ 22#5 := by intro hz;subst j;revert hj;decide
    have g23 : j ≠ 23#5 := by intro hz;subst j;revert hj;decide
    have g24 : j ≠ 24#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g22,g23,g24,reg j hj]

variable {j left : Nat}

theorem slotRead (e : Boundary b s q) (localMem : Stable (stack s) s.mem m) (hj : j < 16) :
    m.read64 (slotPtr s j) = q.slots j := by
  refine Eq.trans (fixed localMem ?_) (e.slots j hj)
  intro x hit loc
  exact e.distinct x (.inl loc) (slice (by omega : 136+8*j+8 ≤ 264) hit)
theorem testStep
    (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 72 m v) (pos : position s q j left v)
    (localMem : Stable (stack s) s.mem m) (hj : j < 16) :
    ∃ u, Single b v (testTrace b s (slotPtr s j)) u ∧
      StateAt b s (if q.slots j = ShellAcceptOne.invalid then 100 else 84) m u ∧ position s q j left u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨⟨ct,ev,nv⟩,ptr,slot,remaining⟩ := pos
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv ptr slot remaining
  have rd := safe.2.1 _ _ ((e.table j hj).1)
  have val := slotRead e localMem hj
  apply execute (xs:=testPath)
  simp only [StateAt,cursor,position]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    testPath,testTrace,ip,live,stk,mem,
    im,tp,vec,ct,ev,nv,
    ptr,slot,remaining,rd,val,noneWord]
  all_goals by_cases cond : q.slots j = ShellAcceptOne.invalid <;> simp [cond,word,BitVec.add_assoc,RegFile.write,ip,live,stk,mem,im,tp,vec,ct,ev,nv,ptr,slot,remaining,rd,val,noneWord]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g9 : j ≠ 9#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g9,reg j hj]
theorem advanceStep
    (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 84 m v) (pos : position s q j (left+1) v) (limit : left < 16) :
    ∃ u, Single b v (advanceTrace b s) u ∧
      StateAt b s (if left = 0 then 96 else 72) m u ∧ position s q (j+1) left u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨⟨ct,ev,nv⟩,ptr,slot,remaining⟩ := pos
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv ptr slot remaining

  have slotAdd : slotPtr s j + 8#64 = slotPtr s (j+1) := by
    unfold slotPtr
    rw [show 136+8*(j+1) = 136+8*j+8 by omega]
    simp only [word,BitVec.ofNat_add,BitVec.add_assoc]
  have remaining' : word (left+1)-1#64 = word left := by
    rw [word,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have empty : word left = 0#64 ↔ left = 0 := by
    rw [← BitVec.toNat_inj]
    simp only [word,BitVec.toNat_ofNat]
    omega
  apply execute (xs:=advancePath)
  simp only [StateAt,cursor,position]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    advancePath,advanceTrace,ip,live,stk,mem,
    im,tp,vec,ct,ev,nv,
    ptr,slot,remaining,slotAdd,remaining',empty,
    BitVec.ofNat_add,BitVec.add_sub_cancel]
  all_goals by_cases cond : left = 0 <;> simp [cond,word,BitVec.add_assoc,RegFile.write,ip,live,stk,mem,im,tp,vec,ct,ev,nv,ptr,slot,remaining,slotAdd,remaining',empty,BitVec.ofNat_add,BitVec.add_sub_cancel]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g22 : j ≠ 22#5 := by intro hz;subst j;revert hj;decide
    have g24 : j ≠ 24#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g22,g24,reg j hj]
theorem fullStep
    (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 96 m v) :
    ∃ u, Single b v (fullTrace b s) u ∧
      StateAt b s 224 m u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec
  apply execute (xs:=fullPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    fullPath,fullTrace,ip,live,stk,mem,
    im,tp,vec]
  exact ⟨reg,vec⟩

end Libp2p.ShellAcceptPending.ARM64.Windows
