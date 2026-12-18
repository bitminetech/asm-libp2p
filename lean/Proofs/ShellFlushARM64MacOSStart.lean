import Proofs.ShellFlushARM64MacOSLeave
namespace Libp2p.ShellFlush.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {τ : Word} {q : ShellConnEvent.Request} {l : ShellDrop.Lease}

theorem roomWord (q : ShellConnEvent.Request) (valid : ShellConnEvent.Valid q) :
    (word q.extent - word q.offset - word q.count).toNat = q.room := by
  have lim := valid.sizeFits
  have enough := valid.within
  unfold ShellConnEvent.Request.room ShellConnEvent.Request.cursor
  unfold ShellConnEvent.Request.cursor at enough
  rw [BitVec.toNat_sub_of_le,BitVec.toNat_sub_of_le] <;>
    simp only [BitVec.le_def,word,BitVec.toNat_ofNat,BitVec.toNat_sub] <;> omega


theorem roomCheck (q : ShellConnEvent.Request) (valid : ShellConnEvent.Valid q) :
    ((word q.extent - word q.offset - word q.count).toNat < 64 ↔ q.room < 64) ∧
    (64 ≤ (word q.extent - word q.offset - word q.count).toNat ↔ 64 ≤ q.room) := by
  simp only [roomWord q valid,iff_self,and_self]

theorem emptyStep
    (e : Boundary τ b s q l) (safe : Stable (owned τ s q) s.mem m)
    (h : StateAt b s 28 m v)
    (ct : v.readReg64 (.gpr 19) = context s)
    (ev : v.readReg64 (.gpr 20) = events s)
    (localMem : Stable (temporary τ s) s.mem m) :
    ∃ u, Single b v (emptyTrace b s) u ∧
      StateAt b s (if used s = 0 then 264 else 36) m u ∧
      u.readReg64 (.gpr 19) = context s ∧ u.readReg64 (.gpr 20) = events s ∧ u.readReg64 (.gpr 22) = word (used s) := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev
  have read := safe.2.1 _ _ (e.read 24 (by decide))
  have eq : m.read64 (context s+word 24) = word (used s) := by
    rw [localRead e localMem 24 (by decide)]
    exact (BitVec.ofNat_toNat 64 (s.mem.read64 (context s+word 24))).symm
  have small : (word (used s) = 0#64 ↔ used s = 0) := by
    have := e.limit
    rw [← BitVec.toNat_inj]
    simp only [word,BitVec.toNat_ofNat]
    omega
  simp [word] at read eq small
  apply execute (xs:=emptyPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    emptyPath,emptyTrace,ip,live,stk,mem,
    im,tp,vec,ct,ev,eq,
    read,small]
  all_goals by_cases cond : used s = 0 <;> simp [cond,word,BitVec.add_assoc,RegFile.write,ip,live,stk,mem,im,tp,vec,ct,ev,eq,read,small]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g22 : j ≠ 22#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g22,reg j hj]
theorem roomStep
    (e : Boundary τ b s q l) (safe : Stable (owned τ s q) s.mem m)
    (h : StateAt b s 36 m v)
    (ct : v.readReg64 (.gpr 19) = context s)
    (ev : v.readReg64 (.gpr 20) = events s)
    (len : v.readReg64 (.gpr 22) = word (used s))
    (localMem : Stable (temporary τ s) s.mem m) :
    ∃ u, Single b v (roomTrace b s) u ∧
      StateAt b s (if q.room < 64 then 268 else 64) m u ∧
      u.readReg64 (.gpr 19) = context s ∧ u.readReg64 (.gpr 20) = events s ∧ u.readReg64 (.gpr 22) = word (used s) ∧ u.readReg64 .x0 = 1 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev len
  have rd0 := safe.2.1 _ _ (e.header 0 (by decide))
  have val0 : m.read64 (events s+word 0) = word q.extent := by
    rw [headerRead e localMem 0 (by decide)]
    simpa [word] using e.extent
  have rd8 := safe.2.1 _ _ (e.header 8 (by decide))
  have val8 : m.read64 (events s+word 8) = word q.offset := by
    rw [headerRead e localMem 8 (by decide)]
    simpa [word] using e.offset
  have rd16 := safe.2.1 _ _ (e.header 16 (by decide))
  have val16 : m.read64 (events s+word 16) = word q.count := by
    rw [headerRead e localMem 16 (by decide)]
    simpa [word] using e.count
  obtain ⟨small,large⟩ := roomCheck q e.valid
  simp [word] at small large rd0 val0 rd8 val8 rd16 val16
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  apply execute (xs:=roomPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    roomPath,roomTrace,ip,live,stk,mem,
    im,tp,vec,ct,ev,len,
    rd0,val0,rd8,val8,rd16,val16,
    al,VarintLength.ARM64.compare_carry,small,large,Nat.not_le]
  all_goals by_cases cond : q.room < 64 <;> simp [cond,word,BitVec.add_assoc,RegFile.write,ip,live,stk,mem,im,tp,vec,ct,ev,len,rd0,val0,rd8,val8,rd16,val16,al,VarintLength.ARM64.compare_carry,small,large,Nat.not_le]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g9 : j ≠ 9#5 := by intro hz;subst j;revert hj;decide
    have g10 : j ≠ 10#5 := by intro hz;subst j;revert hj;decide
    have g11 : j ≠ 11#5 := by intro hz;subst j;revert hj;decide
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g9,g10,g11,g0,reg j hj]
theorem readyStep
    (e : Boundary τ b s q l) (safe : Stable (owned τ s q) s.mem m)
    (h : StateAt b s 64 m v)
    (ct : v.readReg64 (.gpr 19) = context s)
    (ev : v.readReg64 (.gpr 20) = events s)
    (len : v.readReg64 (.gpr 22) = word (used s)) :
    ∃ u, Single b v (readyTrace b s) u ∧
      StateAt b s 72 m u ∧ cursor s 0 (word (used s)) 0 u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev len
  apply execute (xs:=readyPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    readyPath,readyTrace,ip,live,stk,mem,
    im,tp,vec,ct,ev,len]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g21 : j ≠ 21#5 := by intro hz;subst j;revert hj;decide
    have g23 : j ≠ 23#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g21,g23,reg j hj]
theorem okStep
    (e : Boundary τ b s q l) (safe : Stable (owned τ s q) s.mem m)
    (h : StateAt b s 264 m v) :
    ∃ u, Single b v (okTrace b s) u ∧
      StateAt b s 268 m u ∧ u.readReg64 .x0 = 0 := by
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

end Libp2p.ShellFlush.ARM64.MacOS
