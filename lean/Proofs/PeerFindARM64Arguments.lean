import Proofs.PeerFindARM64Segments

namespace Libp2p.PeerFind.ARM64
open Arm64
open VarintLength.ARM64 (read64_after_write64 read64_write64_disjoint)

theorem read_other_argument (m : Memory) (sp value : Address) (p q : Nat)
    (apart : p + 8 ≤ q ∨ q + 8 ≤ p)
    (pbound : p + 8 ≤ 2^64) (qbound : q + 8 ≤ 2^64) :
    (m.write64 (sp + BitVec.ofNat 64 q) value).read64 (sp + BitVec.ofNat 64 p) =
      m.read64 (sp + BitVec.ofNat 64 p) := by
  apply read64_write64_disjoint
  intro i j same
  simp only [BitVec.add_assoc] at same
  have offsets : BitVec.ofNat 64 p + BitVec.ofNat 64 ↑i =
      BitVec.ofNat 64 q + BitVec.ofNat 64 ↑j := by
    have canceled := congrArg (fun x : Address => x - sp) same
    simpa only [BitVec.add_comm sp, BitVec.add_sub_cancel] using canceled
  have sizes := congrArg BitVec.toNat offsets
  have ih := i.isLt
  have jh := j.isLt
  simp only [← BitVec.ofNat_add, BitVec.toNat_ofNat] at sizes
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at sizes
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
theorem argument_words (s : State) :
    let m := argumentsMemory s
    m.read64 (s.sp + 96#64) = 48#64 ∧
    m.read64 (s.sp + 104#64) = 0#64 ∧
    m.read64 (s.sp + 112#64) = 48#64 ∧
    m.read64 (s.sp + 120#64) = 0#64 ∧
    m.read64 (s.sp + 128#64) = s.mem.read64 (s.readReg64 cursor + 16#64) ∧
    m.read64 (s.sp + 136#64) = s.readReg64 queryLength ∧
    m.read64 (s.sp + 144#64) = 0#64 := by
  dsimp only [argumentsMemory]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [read_other_argument _ _ _ 96 144 (by decide) (by decide) (by decide),
      read_other_argument _ _ _ 96 136 (by decide) (by decide) (by decide),
      read_other_argument _ _ _ 96 128 (by decide) (by decide) (by decide),
      read_other_argument _ _ _ 96 120 (by decide) (by decide) (by decide),
      read_other_argument _ _ _ 96 112 (by decide) (by decide) (by decide),
      read_other_argument _ _ _ 96 104 (by decide) (by decide) (by decide)]
    apply read64_after_write64
  · rw [read_other_argument _ _ _ 104 144 (by decide) (by decide) (by decide),
      read_other_argument _ _ _ 104 136 (by decide) (by decide) (by decide),
      read_other_argument _ _ _ 104 128 (by decide) (by decide) (by decide),
      read_other_argument _ _ _ 104 120 (by decide) (by decide) (by decide),
      read_other_argument _ _ _ 104 112 (by decide) (by decide) (by decide)]
    apply read64_after_write64
  · rw [read_other_argument _ _ _ 112 144 (by decide) (by decide) (by decide),
      read_other_argument _ _ _ 112 136 (by decide) (by decide) (by decide),
      read_other_argument _ _ _ 112 128 (by decide) (by decide) (by decide),
      read_other_argument _ _ _ 112 120 (by decide) (by decide) (by decide)]
    apply read64_after_write64
  · rw [read_other_argument _ _ _ 120 144 (by decide) (by decide) (by decide),
      read_other_argument _ _ _ 120 136 (by decide) (by decide) (by decide),
      read_other_argument _ _ _ 120 128 (by decide) (by decide) (by decide)]
    apply read64_after_write64
  · rw [read_other_argument _ _ _ 128 144 (by decide) (by decide) (by decide),
      read_other_argument _ _ _ 128 136 (by decide) (by decide) (by decide)]
    apply read64_after_write64
  · rw [read_other_argument _ _ _ 136 144 (by decide) (by decide) (by decide)]
    apply read64_after_write64
  · apply read64_after_write64


def leftID (s : State) (bound : (s.mem.read64 (s.readReg64 cursor + 16#64)).toNat ≤ 48) :
    PeerID :=
  ⟨ByteEquality.ARM64.snapshot s.mem ⟨s.readReg64 cursor + 24#64, 48⟩,
    ByteEquality.ARM64.snapshot_size _ _, _, bound⟩

def rightID (s : State) (bound : (s.readReg64 queryLength).toNat ≤ 48) : PeerID :=
  ⟨ByteEquality.ARM64.snapshot s.mem ⟨s.readReg64 query, 48⟩,
    ByteEquality.ARM64.snapshot_size _ _, _, bound⟩

theorem arguments_descriptor (s : State) :
    let t := segment s argumentsSites
    ByteEquality.ARM64.descriptor t =
      ⟨48#64, 0#64, 48#64, 0#64, s.mem.read64 (s.readReg64 cursor + 16#64)⟩ ∧
    ByteComparison.ARM64.rightLength t = s.readReg64 queryLength := by
  dsimp only
  obtain ⟨_, mem, _, _, arg, _⟩ := arguments_effect s
  obtain ⟨a, b, c, d, e, f, _⟩ := argument_words s
  simp [ByteEquality.ARM64.descriptor, ByteComparison.ARM64.rightLength, arg, mem,
    BitVec.add_assoc, a, b, c, d, e, f]


open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree)

theorem arguments_agree (s : State) (p : Address) (n : Nat)
    (apart : Disjoint p n s.sp 152) : Agree (argumentsMemory s) s.mem p n := by
  have word (i : Nat) (fits : i + 8 ≤ 152) :
      Disjoint p n (s.sp + BitVec.ofNat 64 i) 8 :=
    fun a input frame => apart a input (subspan fits frame)
  unfold argumentsMemory
  refine Agree.write64 ?_ (word 144 (by decide))
  refine Agree.write64 ?_ (word 136 (by decide))
  refine Agree.write64 ?_ (word 128 (by decide))
  refine Agree.write64 ?_ (word 120 (by decide))
  refine Agree.write64 ?_ (word 112 (by decide))
  refine Agree.write64 ?_ (word 104 (by decide))
  refine Agree.write64 ?_ (word 96 (by decide))
  exact fun _ _ => rfl

theorem snapshot_agree {m n : Memory} {region : Discv5.Baseline.Region}
    (agree : Agree m n region.base region.size) :
    ByteEquality.ARM64.snapshot m region = ByteEquality.ARM64.snapshot n region := by
  unfold ByteEquality.ARM64.snapshot
  congr 1
  apply Array.ext
  · simp
  · intro i im in'
    rw [Array.getElem_ofFn, Array.getElem_ofFn]
    have fit : i < region.size := by simpa using im
    change UInt8.ofBitVec (m.read8 (region.base + BitVec.ofNat 64 i)) = _
    rw [agree.atByte ⟨i, fit⟩]
    rfl

theorem compare_read (base : Address) (s : State) (i : BitVec 5) (ne : i ≠ 30#5) :
    (compareEntry base s).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  by_cases zero : i = 31#5
  · simp [State.readReg64, zero]
  · simp [compareEntry, State.setPC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, zero, ne]

theorem compare_mem (base : Address) (s : State) :
    (compareEntry base s).mem = s.mem := rfl

theorem compare_descriptor (base : Address) (s : State) :
    ByteEquality.ARM64.descriptor (compareEntry base s) = ByteEquality.ARM64.descriptor s ∧
    ByteComparison.ARM64.rightLength (compareEntry base s) = ByteComparison.ARM64.rightLength s := by
  have ptr : (compareEntry base s).readReg64 .x0 = s.readReg64 .x0 :=
    compare_read base s 0 (by decide)
  simp only [ByteEquality.ARM64.descriptor, ByteComparison.ARM64.rightLength, compare_mem, ptr,
    and_self]

theorem ready_arguments (base : Address) (s : State) :
    let t := compareEntry base (segment s argumentsSites)
    t.mem = argumentsMemory s ∧
    t.readReg64 .x0 = s.sp + 96#64 ∧
    t.readReg64 .x1 = s.readReg64 cursor + 24#64 ∧
    t.readReg64 inputLength = s.readReg64 query ∧
    t.readReg64 output = s.sp + 144#64 := by
  dsimp only
  let v := segment s argumentsSites
  obtain ⟨_, mem, _, _, a, b, c, d, _⟩ := arguments_effect s
  refine ⟨(compare_mem base v).trans mem, ?_, ?_, ?_, ?_⟩
  · exact (compare_read base v 0 (by decide)).trans a
  · exact (compare_read base v 1 (by decide)).trans b
  · exact (compare_read base v 2 (by decide)).trans c
  · exact (compare_read base v 3 (by decide)).trans d

private theorem evaluate_congr (job job' : ByteComparison.Job) (same : job = job')
    (l r l' r' : ByteArray) (el : l = l') (er : r = r')
    (hl : l.size = job.leftExtent) (hr : r.size = job.rightExtent)
    (hl' : l'.size = job'.leftExtent) (hr' : r'.size = job'.rightExtent) :
    ByteComparison.evaluate job l r hl hr = ByteComparison.evaluate job' l' r' hl' hr' := by
  cases same
  cases el
  cases er
  rfl

private theorem outcome_from_words (t : State) (s : State)
    (lenL : (s.mem.read64 (s.readReg64 cursor + 16#64)).toNat ≤ 48)
    (lenR : (s.readReg64 queryLength).toNat ≤ 48)
    (apartL : Disjoint (s.readReg64 cursor + 24#64) 48 s.sp 152)
    (apartR : Disjoint (s.readReg64 query) 48 s.sp 152)
    (mem : t.mem = argumentsMemory s)
    (a : t.readReg64 .x1 = s.readReg64 cursor + 24#64)
    (b : t.readReg64 inputLength = s.readReg64 query)
    (desc : ByteEquality.ARM64.descriptor t =
      ⟨48#64, 0#64, 48#64, 0#64, s.mem.read64 (s.readReg64 cursor + 16#64)⟩)
    (rightLength : ByteComparison.ARM64.rightLength t = s.readReg64 queryLength) :
    ByteComparison.ARM64.outcome t = some (equalID (leftID s lenL) (rightID s lenR)) := by
  have jl : ByteEquality.ARM64.leftRegion t = ⟨s.readReg64 cursor + 24#64, 48⟩ := by
    simp [ByteEquality.ARM64.leftRegion, a, desc]
  have jr : ByteEquality.ARM64.rightRegion t = ⟨s.readReg64 query, 48⟩ := by
    change t.readReg64 .x2 = _ at b
    simp [ByteEquality.ARM64.rightRegion, b, desc]
  have leftSnap : ByteEquality.ARM64.snapshot t.mem (ByteEquality.ARM64.leftRegion t) =
      (leftID s lenL).bytes := by
    rw [mem, jl]
    exact snapshot_agree (arguments_agree s _ _ apartL)
  have rightSnap : ByteEquality.ARM64.snapshot t.mem (ByteEquality.ARM64.rightRegion t) =
      (rightID s lenR).bytes := by
    rw [mem, jr]
    exact snapshot_agree (arguments_agree s _ _ apartR)
  have job : ByteComparison.ARM64.job t =
      { leftExtent := 48, rightExtent := 48, leftOffset := 0, rightOffset := 0
        count := (leftID s lenL).length, rightLength := (rightID s lenR).length } := by
    unfold ByteComparison.ARM64.job
    rw [desc, rightLength]
    rfl
  unfold ByteComparison.ARM64.outcome
  exact (evaluate_congr _ _ job _ _ _ _ leftSnap rightSnap _ _
    (leftID s lenL).sizeFits (rightID s lenR).sizeFits).trans
      (comparator (leftID s lenL) (rightID s lenR))

theorem comparator_outcome (base : Address) (s : State)
    (lenL : (s.mem.read64 (s.readReg64 cursor + 16#64)).toNat ≤ 48)
    (lenR : (s.readReg64 queryLength).toNat ≤ 48)
    (apartL : Disjoint (s.readReg64 cursor + 24#64) 48 s.sp 152)
    (apartR : Disjoint (s.readReg64 query) 48 s.sp 152) :
    ByteComparison.ARM64.outcome (compareEntry base (segment s argumentsSites)) =
      some (equalID (leftID s lenL) (rightID s lenR)) := by
  obtain ⟨mem, _, a, b, _⟩ := ready_arguments base s
  obtain ⟨descriptor, length⟩ := arguments_descriptor s
  obtain ⟨desc, len⟩ := compare_descriptor base (segment s argumentsSites)
  exact outcome_from_words _ s lenL lenR apartL apartR mem a b
    (desc.trans descriptor) (len.trans length)

#print axioms comparator_outcome

end Libp2p.PeerFind.ARM64
