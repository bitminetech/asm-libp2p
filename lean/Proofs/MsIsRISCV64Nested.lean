import Proofs.MsIsRISCV64Geometry

namespace Libp2p.MsIs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (address_offset region_contains_offset)

set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

theorem descriptorAtCall {c : Call} {p : Placement} {s t initial : Machine} (e : Entry c p s)
    (memory : t.mem = (patchWords p initial (jobWrites c)).mem) :
    ByteComparison.RISCV64.readJob p t c.job = compareDescriptor c := by
  obtain ⟨a,b,d,f,g,h⟩ := descriptorWords e (initial:=initial) memory
  unfold ByteComparison.RISCV64.readJob ByteEquality.RISCV64.readJob
  have slot0 : c.job + 0#64 = c.slot 2 := stack_index c 2 (by decide)
  have slot1 : c.job + 8#64 = c.slot 3 := stack_index c 3 (by decide)
  have slot2 : c.job + 16#64 = c.slot 4 := stack_index c 4 (by decide)
  have slot3 : c.job + 24#64 = c.slot 5 := stack_index c 5 (by decide)
  have slot4 : c.job + 32#64 = c.slot 6 := stack_index c 6 (by decide)
  have slot5 : c.job + 40#64 = c.slot 7 := stack_index c 7 (by decide)
  have unsigned (v : Address) : extend_value false v = v := by
    change v.signExtend 64 = v
    simp
  simp only [ByteEquality.RISCV64.descriptorWord, unsigned]
  change ByteComparison.RISCV64.Descriptor.mk
    ⟨mappedBytes (p.view t) (c.job + 0#64) 8, mappedBytes (p.view t) (c.job + 8#64) 8,
      mappedBytes (p.view t) (c.job + 16#64) 8, mappedBytes (p.view t) (c.job + 24#64) 8,
      mappedBytes (p.view t) (c.job + 32#64) 8⟩ (mappedBytes (p.view t) (c.job + 40#64) 8) = _
  rw [slot0,slot1,slot2,slot3,slot4,slot5,a,b,d,f,g,h]
  rfl

theorem callRegions {c : Call} {p : Placement} {s : Machine} (e : Entry c p s)
    {r : Region} (member : r ∈ compareInputs c) :
    ∃ region ∈ [c.frame,c.leftRegion,c.rightRegion], ∀ a, r.Contains a → region.Contains a := by
  simp only [compareInputs, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨c.frame,by simp,(jobPart e 40 (by decide)).2⟩
  · exact ⟨c.leftRegion,by simp,fun _ h => h⟩
  · exact ⟨c.rightRegion,by simp,fun _ h => h⟩

theorem physicalWriteApart {c : Call} {p : Placement} {s : Machine} (e : Entry c p s)
    {r text : Region} (member : r ∈ ByteComparison.RISCV64.writeRegions c.job c.out)
    (code : text ∈ c.code) :
    MplexHeader.RISCV64.physicalApart p r text := by
  simp only [ByteComparison.RISCV64.writeRegions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact fun a inside b atText => e.framePrivate text (by exact List.mem_append_left _ (List.mem_append_left _ code))
      a ((nestedPart e).2 a inside) b atText
  · exact e.outputPrivate text (List.mem_append_left _ (List.mem_append_left _ code))

theorem compareBoundary {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    (stable : Stable p s t) :
    ByteComparison.RISCV64.Boundary p t (callee c.base) (ByteComparison.RISCV64.writeRegions c.job c.out) := by
  constructor
  · intro u h
    have dec := e.profile u (comparatorStable stable h)
    exact ⟨dec.compressed,dec.noLandingPads⟩
  · intro u h a n size span
    exact e.fetch u (comparatorStable stable h) a n size ⟨c.compareText,by simp [Call.code],span⟩
  · intro r member a ha i hi
    have valid := e.valid c.compareText (by simp [Call.protected, Call.code])
    have fits : ByteComparison.RISCV64.image.length ≤ c.compareText.size := by
      change ByteComparison.RISCV64.image.length ≤ ByteComparison.RISCV64.executableExtent
      decide +kernel
    exact physicalWriteApart e member (text := c.compareText) (by simp [Call.code]) a ha _
      (region_contains_offset _ valid i (Nat.lt_of_lt_of_le hi fits))

theorem outputSpan {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    Span c.outputRegion c.out 8 :=
  fun i hi => region_contains_offset _ (output_valid e) i hi

theorem outputOffset {c : Call}
    {a : Address} (inside : c.outputRegion.Contains a) :
    ∃ i < 8, a = c.out + BitVec.ofNat 64 i := by
  change c.out.toNat ≤ a.toNat ∧ a.toNat < c.out.toNat + 8 at inside
  let i := a.toNat - c.out.toNat
  have bound : i < 8 := by omega
  refine ⟨i,bound,BitVec.eq_of_toNat_eq ?_⟩
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64)]
  have aBound := a.isLt
  rw [Nat.mod_eq_of_lt (by omega : c.out.toNat + i < 2^64)]
  omega

theorem outputAddress {c : Call} {p : Placement} {s : Machine} (e : Entry c p s)
    {a : Address} (span : Span c.outputRegion a 8) :
    a = c.out := by
  have low := span 0 (by decide)
  have high := span 7 (by decide)
  simp only [BitVec.add_zero] at low
  change c.out.toNat ≤ a.toNat ∧ a.toNat < c.out.toNat + 8 at low
  change c.out.toNat ≤ (a + 7#64).toNat ∧ (a + 7#64).toNat < c.out.toNat + 8 at high
  have valid := output_valid e
  change c.out.toNat + 8 ≤ 2^64 at valid
  have upper := a.isLt
  have sum : (a + 7#64).toNat = (a.toNat+7) % 2^64 := BitVec.toNat_add _ _
  rw [sum] at high
  apply BitVec.eq_of_toNat_eq
  omega

theorem leafBoundary {c : Call} {p : Placement} {s t u : Machine} (e : Entry c p s)
    (stable : Stable p s t) (later : ByteComparison.RISCV64.Stable p t u) :
    ByteEquality.RISCV64.Boundary p u (ByteComparison.RISCV64.callee (callee c.base))
      (compareInputs c) c.outputRegion := by
  have compose (v : Machine) (rest : ByteEquality.RISCV64.Stable p u v) : Stable p s v :=
    comparatorStable (comparatorStable stable later) (leafStable rest)
  constructor
  · intro v vStable
    have dec := e.profile v (compose v vStable)
    exact ⟨dec.compressed,dec.noLandingPads⟩
  · intro v vStable a n count within
    exact e.fetch v (compose v vStable) a n count ⟨c.equalText,by simp [Call.code],within⟩
  · intro v vStable a n count allowed align
    obtain ⟨r,member,span⟩ := allowed
    obtain ⟨outer,listed,part⟩ := callRegions e member
    exact e.mappedData v (compose v vStable) a n count
      ⟨outer,listed,fun i hi => part _ (span i hi)⟩ align
  · intro v vStable a _ _
    exact e.unmasked v (compose v vStable) a
  · intro v vStable
    exact e.userRAM v (compose v vStable)
  · intro v vStable a span _
    rw [outputAddress e span]
    have w := e.write v (compose v vStable) c.out (Or.inr rfl)
    exact ⟨w.trans,w.permit,w.data,w.unmasked,w.mstatus,w.user,w.translationMode⟩
  · intro a span
    rw [outputAddress e span]
    exact e.contiguous _ (Or.inr rfl)
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := outputOffset ha
    rw [e.contiguous _ (Or.inr rfl) i hi]
    exact e.ordinary _ (Or.inr rfl) i hi
  · intro a ha i hi
    have valid := e.valid c.equalText (by simp [Call.protected,Call.code])
    have fits : ByteEquality.RISCV64.image.length ≤ c.equalText.size := by
      change ByteEquality.RISCV64.image.length ≤ ByteEquality.RISCV64.executableExtent
      decide +kernel
    exact e.outputPrivate c.equalText (by simp [Call.code]) a ha _
      (region_contains_offset _ valid i (Nat.lt_of_lt_of_le hi fits))
  · intro a b ha hb eq
    obtain ⟨i,hi,rfl⟩ := outputOffset ha
    obtain ⟨j,hj,rfl⟩ := outputOffset hb
    rw [e.contiguous _ (Or.inr rfl) i hi, e.contiguous _ (Or.inr rfl) j hj] at eq
    have same := congrArg BitVec.toNat ((BitVec.add_right_inj (p.physical c.out)).mp eq)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : j < 2^64)] at same
    rw [same]

end Libp2p.MsIs.RISCV64
