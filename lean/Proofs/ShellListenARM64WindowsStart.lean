import Proofs.ShellListenARM64WindowsWorkspace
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

theorem resultPtrStep
    (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 28 m v)
    (ct : v.readReg64 (.gpr 19) = context s)
    (ev : v.readReg64 (.gpr 20) = input s)
    (arg : v.readReg64 (.gpr 2) = result s) :
    ∃ u, Single b v (resultPtrTrace b s) u ∧
      StateAt b s 32 m u ∧ cursor s q u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev arg
  apply execute (xs:=resultPtrPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    resultPtrPath,resultPtrTrace,ip,live,stk,mem,
    im,tp,vec,ct,ev,arg]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g21 : j ≠ 21#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g21,reg j hj]
theorem okStep
    (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 348 m v) :
    ∃ u, Single b v (okTrace b s) u ∧
      StateAt b s 352 m u ∧ u.readReg64 .x0 = 0 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec
  apply execute (xs:=okPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    okPath,okTrace,ip,live,stk,mem,
    im,tp,vec]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g0,reg j hj]
theorem capacityStep
    (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 44 m v) (c : cursor s q v)
    (count : m.read64 (context s+32) = word q.count) :
    ∃ u, Single b v (capacityTrace b s) u ∧
      StateAt b s (if 4 ≤ q.count then 344 else 60) m u ∧ cursor s q u ∧ u.readReg64 (.gpr 23) = invalid .windows := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec  ct ev nv
  have rd := safe.2.1 _ _ (e.counters.1)
  have nat : (word q.count).toNat = q.count := by
    have := e.valid.bound
    simp [word];omega
  simp [word] at count nat rd
  have modEq := Nat.mod_eq_of_lt nat
  apply execute (xs:=capacityPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    capacityPath,capacityTrace,ip,live,stk,mem,
    im,tp,vec,ct,ev,nv,
    count,rd,modEq,invalid,VarintLength.ARM64.compare_carry,Nat.not_le]
  all_goals by_cases cond : 4 ≤ q.count <;> simp [cond,word,BitVec.add_assoc,RegFile.write,ip,live,stk,mem,im,tp,vec,ct,ev,nv,count,rd,modEq,invalid,VarintLength.ARM64.compare_carry,Nat.not_le]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g9 : j ≠ 9#5 := by intro hz;subst j;revert hj;decide
    have g23 : j ≠ 23#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g9,g23,reg j hj]
theorem familyTestStep
    (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 60 m v) (c : cursor s q v) :
    ∃ u, Single b v (familyTestTrace b s) u ∧
      StateAt b s (if q.address.family = 6 then 76 else 80) m u ∧ cursor s q u ∧ u.readReg64 .x0 = 2 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec  ct ev nv
  have rd := safe.2.1 _ _ (e.readFamily)
  have val : m.read64 (input s) = q.address.family := by
    refine Eq.trans (fixed safe ?_) e.familyRead
    intro x hit own
    apply e.inputFree _ own
    exact slice (p:=input s) (k:=0) (by decide : 0+8 ≤ 32)
      (by simpa [word] using hit)
  apply execute (xs:=familyTestPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    familyTestPath,familyTestTrace,ip,live,stk,mem,
    im,tp,vec,ct,ev,nv,
    val,rd]
  all_goals rcases e.valid.family with f|f <;> simp [f,VarintLength.ARM64.compareFlags,AddWithCarry64]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g9 : j ≠ 9#5 := by intro hz;subst j;revert hj;decide
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g9,g0,reg j hj]
theorem ipv6Step
    (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 76 m v) (c : cursor s q v) :
    ∃ u, Single b v (ipv6Trace b s) u ∧
      StateAt b s 80 m u ∧ cursor s q u ∧ u.readReg64 .x0 = 23 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec  ct ev nv
  apply execute (xs:=ipv6Path)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    ipv6Path,ipv6Trace,ip,live,stk,mem,
    im,tp,vec,ct,ev,nv]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g0,reg j hj]

end Libp2p.ShellListen.ARM64.Windows
