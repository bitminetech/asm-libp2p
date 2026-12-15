import Proofs.ConnOutARM64Prepare

namespace Libp2p.ConnOut.ARM64
open Arm64
open MsPut.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request}

theorem compare_z (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).2.z = (a == b) := by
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

theorem stepCopy (e : CallBoundary b s q) (f : fits q) {i : Nat} (hi : i < q.message.total)
    (a : Cursor b s t q i) :
    ∃ u, Segment b t [(b+72,[]),(b+76,[]),(b+80,[.read (address (frame s+40) i) 1]),
      (b+84,[.write (address (dest (s.readReg64 .x0) q) i) 1]),(b+88,[]),(b+92,[])] u ∧
      Cursor b s u q (i+1) ∧ u.mem =
        t.mem.write8 (address (dest (s.readReg64 .x0) q) i) (payload q i) := by
  have limit := (size e.valid).2
  have st := mainStable e.valid a.writes
  have im := loaded e st (fun _ => ordinary e.valid)
  have src : stackByte s (address (frame s+40) i) :=
    subrange 40 (by decide : 40+136 ≤ 176) (atAddr _ (by omega))
  have dst : updates s q (address (dest (s.readReg64 .x0) q) i) :=
    ⟨f,.inr (.inr (atAddr _ hi))⟩
  have read := st.2.1 _ _ (byteRW e _ (.inl src)).1
  have write := (st.2.2.1 _ _).trans (byteRW e _ (.inr (inside e.valid dst))).2
  have val := fromStage e a.writes i hi
  have wh := byteStable a.writes (.inr dst) (payload q i)
  have im' := loaded e (mainStable e.valid wh) (fun _ => ordinary e.valid)
  have ne : (BitVec.ofNat 64 i == BitVec.ofNat 64 q.message.total) = false := by
    apply Bool.eq_false_iff.mpr
    intro eq; rw [beq_iff_eq] at eq
    have h := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : q.message.total < 2^64)] at h
    omega
  have r0 := a.result
  have r1 := a.input
  have r2 := a.idx
  have r3 := a.count
  have r5 := a.output
  simp [address,dest,State.readReg64,RegFile.read] at r0 r1 r2 r3 r5 im' read write val
  let path : List (Fin 26) := [18,19,20,21,22,23]
  have loc : Located b t path := by
    simp [path,Located,allowed,scalar,address,r64,State.setPC,State.writeReg64,State.setMem,
      State.setPState,RegFile.read,RegFile.write,State.readReg64,a.pc,a.live,im,im',compare_z,
      ne,r1,r2,r3,r5,read,write,val]
  have recd : trace b t path = [(b+72,[]),(b+76,[]),(b+80,[.read (address (frame s+40) i) 1]),
      (b+84,[.write (address (dest (s.readReg64 .x0) q) i) 1]),(b+88,[]),(b+92,[])] := by
    simp [path,trace,scalar,address,r64,accesses,instructions,MsPut.ARM64.accesses,dest,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,
      evalAddrMode,extendVal,State.setPState,a.pc,compare_z,ne,r1,r2,r3,r5]
  have mem : (roll b t path).mem =
      t.mem.write8 (address (dest (s.readReg64 .x0) q) i) (payload q i) := by
    simp [roll,path,scalar,address,r64,dest,State.setPC,State.setPState,State.writeReg64,State.setMem,
      State.readReg64,RegFile.read,RegFile.write,compare_z,ne,r1,r2,r3,r5,val]
  refine ⟨_,recd ▸ loc.run,?_,mem⟩
  apply Cursor.mk
  · apply Fixed.mk
    · simp [roll,path,scalar,address,r64,State.setPC,State.setPState,State.writeReg64,State.setMem,
        State.readReg64,RegFile.read,RegFile.write,compare_z,ne,r2,r3,a.live]
    · simp [roll,path,scalar,address,r64,State.setPC,State.setPState,State.writeReg64,State.setMem,
        State.readReg64,RegFile.read,RegFile.write,compare_z,ne,r2,r3,a.stack]
    · simpa [roll,path,scalar,address,r64,State.setPC,State.setPState,State.writeReg64,State.setMem,
        State.readReg64,RegFile.read,RegFile.write,compare_z,ne,r2,r3,ambient] using a.other
    intro j hj h29 h30 h31
    have small (k : BitVec 5) (h : k.toNat < 16) : j ≠ k := by intro eq; subst j; omega
    refine Eq.trans ?_ (a.regs j hj h29 h30 h31)
    simp [roll,path,scalar,address,r64,State.setPC,State.setPState,State.writeReg64,State.setMem,
      State.readReg64,RegFile.read,RegFile.write,compare_z,ne,r2,r3,h31,small 2#5 (by decide),small 6#5 (by decide)]
  · simp [roll,path,scalar,address,State.setPC]
  · rw [mem]; exact wh
  all_goals simp [roll,path,scalar,address,r64,dest,State.setPC,State.setPState,State.writeReg64,State.setMem,
    State.readReg64,RegFile.read,RegFile.write,compare_z,ne,r0,r1,r2,r3,r5,BitVec.ofNat_add]

end Libp2p.ConnOut.ARM64
