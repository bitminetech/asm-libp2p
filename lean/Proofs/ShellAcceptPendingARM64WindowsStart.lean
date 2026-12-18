import Proofs.ShellAcceptPendingARM64WindowsLeave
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

theorem roomWord (q : Request) (valid : Valid q) :
    (word q.extent - word q.offset - word q.count).toNat = q.room := by
  have lim := valid.limit
  have enough := valid.bounded
  unfold Request.room Request.cursor
  unfold Request.cursor at enough
  rw [BitVec.toNat_sub_of_le,BitVec.toNat_sub_of_le] <;>
    simp only [BitVec.le_def,word,BitVec.toNat_ofNat,BitVec.toNat_sub] <;> omega

def cursor (s : State) (q : Request) (v : State) :=
  v.readReg64 (.gpr 19) = context s ∧ v.readReg64 (.gpr 20) = events s ∧
  v.readReg64 (.gpr 21) = q.listener

def Header (s : State) (p : Request) (m : Memory) :=
  m.read64 (events s) = word p.extent ∧
  m.read64 (events s+8) = word p.offset ∧
  m.read64 (events s+16) = word p.count

theorem roomCheck (q : Request) (valid : Valid q) :
    ((word q.extent - word q.offset - word q.count).toNat < 56 ↔ q.room < 56) ∧
    (56 ≤ (word q.extent - word q.offset - word q.count).toNat ↔ 56 ≤ q.room) := by
  simp only [roomWord q valid,iff_self,and_self]

theorem indexStep
    (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 28 m v)
    (ct : v.readReg64 (.gpr 19) = context s)
    (ev : v.readReg64 (.gpr 20) = events s)
    (arg : v.readReg64 (.gpr 2) = indexPtr s) :
    ∃ u, Single b v (indexTrace b s) u ∧
      StateAt b s 32 m u ∧ cursor s q u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev arg
  have index := safe.2.1 _ _ (e.readIndex)
  have iv : m.read64 (indexPtr s) = q.listener :=
    (fixed safe (fun _ hit own => e.indexFree _ own hit)).trans e.index
  apply execute (xs:=indexPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    indexPath,indexTrace,ip,live,stk,mem,
    im,tp,vec,ct,ev,arg,
    index,iv]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g21 : j ≠ 21#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g21,reg j hj]
variable {p : Request}

theorem roomStep
    (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 32 m v) (c : cursor s q v)
    (valid : Valid p) (hdr : Header s p m) :
    ∃ u, Single b v (roomTrace b s) u ∧
      StateAt b s (if p.room < 56 then 224 else 56) m u ∧ cursor s q u ∧ u.readReg64 (.gpr 10) = word p.offset ∧ u.readReg64 (.gpr 11) = word p.count := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec  ct ev nv
  obtain ⟨val0,val8,val16⟩ := hdr
  have rd0 := safe.2.1 _ _ (e.header 0 (by decide))
  have rd8 := safe.2.1 _ _ (e.header 8 (by decide))
  have rd16 := safe.2.1 _ _ (e.header 16 (by decide))
  obtain ⟨small,large⟩ := roomCheck p valid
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
    im,tp,vec,ct,ev,nv,
    rd0,val0,rd8,val8,rd16,val16,
    al,VarintLength.ARM64.compare_carry,small,large,Nat.not_le]
  all_goals by_cases cond : p.room < 56 <;> simp [cond,word,BitVec.add_assoc,RegFile.write,ip,live,stk,mem,im,tp,vec,ct,ev,nv,rd0,val0,rd8,val8,rd16,val16,al,VarintLength.ARM64.compare_carry,small,large,Nat.not_le]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g9 : j ≠ 9#5 := by intro hz;subst j;revert hj;decide
    have g10 : j ≠ 10#5 := by intro hz;subst j;revert hj;decide
    have g11 : j ≠ 11#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g9,g10,g11,reg j hj]
theorem okStep
    (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 224 m v) :
    ∃ u, Single b v (okTrace b s) u ∧
      StateAt b s 228 m u ∧ u.readReg64 .x0 = 0 := by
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

end Libp2p.ShellAcceptPending.ARM64.Windows
