import Proofs.MsIsRISCV64Nested

namespace Libp2p.MsIs.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord address_offset region_contains_offset applyPeerWrites)
open ByteComparison.RISCV64 (jobAddress stackRegion linkSlot writeRegions readJob publicTrace)
set_option maxRecDepth 7000
set_option maxHeartbeats 3500000

variable {c : Call} {p : Placement} {s t u : Machine}

theorem slotAligned (e : Entry c p s) (i : Nat) : (c.slot i).toNat % 8 = 0 := by
  have st := e.stackAligned
  have lo := e.stackLower
  unfold Call.slot Call.stackBase
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_sub_of_le (show (80 : Address) ≤ c.stack from BitVec.le_def.mpr lo)]
  change ((c.stack.toNat - 80 + 8 * i % 2^64) % 2^64) % 8 = 0
  omega

theorem jobAligned (e : Entry c p s) : c.job.toNat % 8 = 0 := by
  have x := slotAligned e 2
  rw [← stack_index c 2 (by decide)] at x
  simpa only [show (BitVec.ofNat 64 (8 * (2 - 2))) = 0#64 from rfl,BitVec.add_zero] using x

theorem descriptorOffset (off : BitVec 12) (h : off ∈ [0,8,16,24,32,40]) :
    ∃ j : Fin 6, jobAddress c.job off = c.slot (j.val+2) ∧
      jobAddress c.job off = c.job + BitVec.ofNat 64 (8*j.val) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,stack_index c 2 (by decide),rfl⟩
  · exact ⟨1,stack_index c 3 (by decide),rfl⟩
  · exact ⟨2,stack_index c 4 (by decide),rfl⟩
  · exact ⟨3,stack_index c 5 (by decide),rfl⟩
  · exact ⟨4,stack_index c 6 (by decide),rfl⟩
  · exact ⟨5,stack_index c 7 (by decide),rfl⟩

theorem descriptorGrant (e : Entry c p s) (st : Stable p s t) :
    ByteComparison.RISCV64.DescriptorAccess p t c.job := by
  constructor
  · intro v h off ho
    obtain ⟨j,eq,_⟩ := descriptorOffset (c:=c) off ho
    rw [eq]
    exact e.read v (comparatorStable st h) _ (slot_read c ⟨j.val+2,by omega⟩)
  · exact fun v h _ _ => e.unmasked v (comparatorStable st h) _
  · intro off ho
    obtain ⟨j,eq,_⟩ := descriptorOffset (c:=c) off ho
    rw [eq]
    exact slotAligned e _
  · intro off ho i hi
    obtain ⟨j,_,eq⟩ := descriptorOffset (c:=c) off ho
    rw [eq,address_offset]
    exact region_contains_offset _ (jobPart e 48 (by decide)).1 _ (show 8*j.val + i < 48 by omega)
  · exact fun v h => e.userRAM v (comparatorStable st h)

theorem frameOrdinary (e : Entry c p s) (a : Address) (ha : c.frame.Contains a) :
    p.ordinary (p.physical a) := by
  change c.stackBase.toNat ≤ a.toNat ∧ a.toNat < c.stackBase.toNat + 80 at ha
  let i := a.toNat - c.stackBase.toNat
  let j : Fin 10 := ⟨i/8,by omega⟩
  have hj : j.val = i/8 := rfl
  have eq : a = c.slot j.val + BitVec.ofNat 64 (i%8) := by
    rw [Call.slot,address_offset]
    apply BitVec.eq_of_toNat_eq
    have lt := a.isLt
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 8*j.val + i%8 < 2^64),
      Nat.mod_eq_of_lt (by omega : c.stackBase.toNat + (8*j.val + i%8) < 2^64)]
    omega
  rw [eq,e.contiguous _ (slot_permitted c j) _ (by omega)]
  exact e.ordinary _ (slot_permitted c j) _ (by omega)

theorem putGrant {v : Machine} {a b : Address} (w : VarintLength.RISCV64.OrdinaryWordWrite v a b) :
    VarintPut.RISCV64.OrdinaryWordWrite v a b :=
  ⟨w.trans,w.permit,w.data,w.unmasked,w.mstatus,w.user,w.translationMode⟩

theorem stackGrant (e : Entry c p s) (st : Stable p s t) :
    ByteComparison.RISCV64.StackSave p (callee c.base) c.job t (writeRegions c.job c.out) := by
  refine ⟨by simp [writeRegions],?_,nestedSlotSpan e,?_,?_,
    fun a h => frameOrdinary e a ((nestedPart e).2 a h)⟩
  · rw [comparatorLink]
    exact fun v h => putGrant (e.write v (comparatorStable st h) _ (slot_permitted c 1))
  · rw [comparatorLink]
    exact slotAligned e 1
  · rw [comparatorLink]
    exact e.contiguous _ (slot_permitted c 1)

theorem mismatchGrant (e : Entry c p s) (st : Stable p s t) :
    ByteComparison.RISCV64.MismatchOutput p t c.out (writeRegions c.job c.out) := by
  refine ⟨by simp [writeRegions],fun v h => putGrant (e.write v (comparatorStable st h) _ (Or.inr rfl)),
    e.abiAligned _ (by simp),outputSpan e,e.contiguous _ (Or.inr rfl),?_⟩
  intro a ha
  obtain ⟨i,hi,rfl⟩ := outputOffset (c:=c) ha
  rw [e.contiguous _ (Or.inr rfl) _ hi]
  exact e.ordinary _ (Or.inr rfl) _ hi

end Libp2p.MsIs.RISCV64
