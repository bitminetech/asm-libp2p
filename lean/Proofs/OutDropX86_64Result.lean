import Proofs.OutDropX86_64Publish

namespace Libp2p.OutDrop.X86_64

open X86
open MplexHeader (Span Disjoint)
open MplexHeader.X86_64.Memory (Agree)
open VarintPut.X86_64 (Observation)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

open MplexHeader (subspan)

theorem payloadPoint (s : Cpu) (i : Nat) (hi : i < capacity) :
    Span (state s) (8+capacity) (state s + 8#64 + BitVec.ofNat 64 i) :=
  subspan (offset := 8) (size := capacity) (by omega) ⟨i, hi, rfl⟩

theorem toPayload (s : Cpu) (i : Nat) :
    BitVec.ofNat 64 ((state s + 8#64).toNat + i) = state s + 8#64 + BitVec.ofNat 64 i := by
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem headerApart (s : Cpu) (i : Fin capacity) :
    ¬ Span (state s) 8 (state s + 8#64 + BitVec.ofNat 64 i.val) := by
  rintro ⟨j, hj, eq⟩
  rw [BitVec.add_assoc, BitVec.add_right_inj] at eq
  have h := congrArg BitVec.toNat eq
  have bound := i.isLt
  unfold capacity at bound
  rw [BitVec.toNat_add] at h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i.val < 2^64 by omega),
    Nat.mod_eq_of_lt (show j < 2^64 by omega)] at h
  change (8 + i.val) % 2^64 = j at h
  omega

theorem completedBytes {base : Val} {s : Cpu} {m : Mem} (e : Entry base s)
    (valid : accepts (length s) (count s)) (done : Completed base s m) (i : Fin capacity) :
    UInt8.ofBitVec ((publish s m).read (state s + 8#64 + BitVec.ofNat 64 i.val)) =
      payload (bytes s) (length s) (count s) i.val := by
  have original (k : Nat) (hk : k < capacity) :
      Copy.X86_64.byteView (savedFrame base s) ((state s + 8#64).toNat + k) = bytes s k := by
    unfold Copy.X86_64.byteView bytes
    rw [toPayload, savedAgree s e.stateFrame _ (payloadPoint s k hk)]
  have same : (publish s m).read (state s + 8#64 + BitVec.ofNat 64 i.val) =
      m.read (state s + 8#64 + BitVec.ofNat 64 i.val) :=
    VarintPut.X86_64.writeN_frame m (state s) _ (BitVec.ofNat 64 (length s - count s)) 8
      (fun j hj eq => headerApart s i ⟨j,hj,eq⟩)
  have small : (state s + 8#64).toNat + i.val < 2^64 := by
    rw [payloadNat e]
    have := e.stateFits
    have := i.isLt
    omega
  have atByte := done _ small
  have result := (copy_payload (source := (slot s 7).toNat) (state := (state s + 8#64).toNat)
    valid (Copy.X86_64.byteView (savedFrame base s))).2 i.val
  have left : Copy.X86_64.byteView m ((state s + 8#64).toNat + i.val) =
      UInt8.ofBitVec (m.read (state s + 8#64 + BitVec.ofNat 64 i.val)) := by
    unfold Copy.X86_64.byteView
    rw [toPayload]
  rw [same, ← left, atByte, result]
  unfold payload
  split
  · rename_i active
    exact original _ (by omega)
  · exact original _ i.isLt

theorem resultPublished {base : Val} {s t : Cpu} {m : Mem} (e : Entry base s)
    (valid : accepts (length s) (count s)) (done : Completed base s m)
    (mem : t.mem = publish s m) (ok : t.regs.rax = 0) : Result s t := by
  have yes : count s ≤ length s ∧ length s ≤ capacity := valid
  unfold Result
  rw [ok, mem, status, remaining, if_pos yes, if_pos yes]
  exact ⟨rfl, VarintLength.X86_64.read_write_word _ _ _, completedBytes e valid done⟩

theorem preservedReturn {base : Val} {s : Cpu} {m : Mem} (e : Entry base s)
    (valid : accepts (length s) (count s)) (done : Completed base s m) :
    (publish s m).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply Agree.readWord
  intro a member
  apply publishedOutside valid done
  rw [← stackReturn s] at member
  rintro (stack | ⟨_, header | body⟩)
  · rcases stack with ⟨j,hj,eq⟩
    rcases member with ⟨i,hi,ei⟩
    rw [eq, slot, BitVec.add_assoc, BitVec.add_right_inj, ← BitVec.ofNat_add] at ei
    have h := congrArg BitVec.toNat ei
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (show 8*10+i < 2^64 by omega)] at h
    omega
  · exact outsideState (fun h => e.stateFrame a h (slotSpan s 10 member)) header
  · exact e.stateFrame a (restState valid body) (slotSpan s 10 member)

end Libp2p.OutDrop.X86_64
