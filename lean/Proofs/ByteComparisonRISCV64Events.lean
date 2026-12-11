import Proofs.ByteComparisonRISCV64Descriptor
import Proofs.ByteComparisonRISCV64Prefix

namespace Libp2p.ByteComparison.RISCV64

set_option Elab.async false
set_option maxRecDepth 4000

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (Event DataAccess GPR)
open ByteEquality.RISCV64 (descriptorAccess)

def publicAccess (job sp out : Address) (i : Index) : List DataAccess :=
  match i.val with
  | 1 => [⟨linkSlot sp, 8, true⟩]
  | 2 => [descriptorAccess job 32]
  | 3 => [descriptorAccess job 40]
  | 5 => [descriptorAccess job 0]
  | 6 => [descriptorAccess job 8]
  | 10 => [descriptorAccess job 16]
  | 11 => [descriptorAccess job 24]
  | 15 => [⟨out, 8, true⟩]
  | 21 => [⟨linkSlot sp, 8, false⟩]
  | _ => []

def publicEvent (base job sp out : Address) (i : Index) : Event :=
  (sitePC base i, publicAccess job sp out i)

def Within (reads writes : List Region) (access : DataAccess) : Prop :=
  ∃ r ∈ (if access.write then writes else reads), Span r access.address access.width

theorem wrapperAccessWithin {p : Placement} {base job sp out : Address} {s : Machine}
    {inputs writes : List Region} (access : DescriptorAccess p s job) (save : StackSave p base sp s writes)
    (outSpan : Span ⟨out, 8⟩ out 8) (outMember : (⟨out, 8⟩ : Region) ∈ writes) (i : Index) :
    ∀ a ∈ (publicEvent base job sp out i).2,
      Within (⟨job, 48⟩ :: stackRegion sp :: inputs) writes a := by
  intro a seen
  have desc (o : BitVec 12) (h : o ∈ ([0, 8, 16, 24, 32, 40] : List (BitVec 12))) :
      Within (⟨job, 48⟩ :: stackRegion sp :: inputs) writes (descriptorAccess job o) :=
    ⟨⟨job, 48⟩, by simp [descriptorAccess], access.span o h⟩
  change a ∈ publicAccess job sp out i at seen
  unfold publicAccess at seen
  split at seen <;> simp only [List.mem_singleton, List.not_mem_nil] at seen
  · subst a
    exact ⟨stackRegion sp, save.allowed, save.span⟩
  · subst a; exact desc 32 (by decide)
  · subst a; exact desc 40 (by decide)
  · subst a; exact desc 0 (by decide)
  · subst a; exact desc 8 (by decide)
  · subst a; exact desc 16 (by decide)
  · subst a; exact desc 24 (by decide)
  · subst a
    exact ⟨⟨out, 8⟩, outMember, outSpan⟩
  · subst a
    exact ⟨stackRegion sp, by simp, save.span⟩

theorem publicEvent_instruction {base job sp out : Address} {i : Index}
    (valid : (⟨base, executableExtent⟩ : Region).Valid) :
    Span ⟨base, executableExtent⟩ (publicEvent base job sp out i).1 4 :=
  code_span base valid _ 4 (site_bounds (siteMember i)).1

theorem jobAccess_data {base job sp out : Address} {i : Index} {offset : BitVec 12} {dst : GPR}
    {s : Machine} (which : JobLoad i offset dst) (known : GPR.descriptor.get s = some job) :
    observation base i s = publicEvent base job sp out i := by
  have read : (rX_bits (.Regidx 10)).run s = .ok job s := GPR.descriptor.read known
  cases which <;>
    simp only [observation, accessAt, publicEvent, publicAccess, descriptorAccess,
      show (siteAt (2 : Index)).scalar = .LOAD (32, .Regidx 10, .Regidx 5, false, 8) by rfl,
      show (siteAt (3 : Index)).scalar = .LOAD (40, .Regidx 10, .Regidx 6, false, 8) by rfl,
      show (siteAt (5 : Index)).scalar = .LOAD (0, .Regidx 10, .Regidx 7, false, 8) by rfl,
      show (siteAt (6 : Index)).scalar = .LOAD (8, .Regidx 10, .Regidx 28, false, 8) by rfl,
      show (siteAt (10 : Index)).scalar = .LOAD (16, .Regidx 10, .Regidx 7, false, 8) by rfl,
      show (siteAt (11 : Index)).scalar = .LOAD (24, .Regidx 10, .Regidx 28, false, 8) by rfl,
      read] <;> rfl

theorem stackAccess_data {base job sp out : Address} {s : Machine}
    (known : s.regs.get? .x2 = some (sp + (-16))) :
    observation base 1 s = publicEvent base job sp out 1 ∧
      observation base 21 s = publicEvent base job sp out 21 := by
  have read := readSP known
  have addr : sp + (-16#64) + sign_extend (m := 64) (8 : BitVec 12) = linkSlot sp := by
    rw [linkSlot, BitVec.sub_eq_add_neg]
    rfl
  constructor
  · unfold observation accessAt
    rw [show (siteAt (1 : Index)).scalar = .STORE (8, .Regidx 1, .Regidx 2, 8) from rfl]
    simp only [read]
    change (sitePC base 1, [DataAccess.mk (sp + (-16#64) + sign_extend (m := 64) (8 : BitVec 12)) 8 true]) =
      (sitePC base 1, [⟨linkSlot sp, 8, true⟩])
    rw [addr]
  · unfold observation accessAt
    rw [show (siteAt (21 : Index)).scalar = .LOAD (8, .Regidx 2, .Regidx 1, false, 8) from rfl]
    simp only [read]
    change (sitePC base 21, [DataAccess.mk (sp + (-16#64) + sign_extend (m := 64) (8 : BitVec 12)) 8 false]) =
      (sitePC base 21, [⟨linkSlot sp, 8, false⟩])
    rw [addr]

theorem outAccess_data {base job sp out : Address} {s : Machine}
    (known : s.regs.get? .x13 = some out) : observation base 15 s = publicEvent base job sp out 15 := by
  have read : (rX_bits (.Regidx 13)).run s = .ok out s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 out known]
  unfold observation accessAt
  rw [show (siteAt (15 : Index)).scalar = .STORE (0, .Regidx 0, .Regidx 13, 8) from rfl]
  simp only [read, show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
  rfl

def cleanSites : List Index := [0, 4, 7, 8, 9, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23]

theorem cleanAccess {base job sp out : Address} {s : Machine} {i : Index}
    (clean : i ∈ cleanSites) : observation base i s = publicEvent base job sp out i := by
  simp only [cleanSites, List.mem_cons, List.not_mem_nil, or_false] at clean
  rcases clean with hint | hint | hint | hint | hint | hint | hint | hint | hint | hint | hint | hint | hint | hint | hint <;>
    subst i <;> rfl

end Libp2p.ByteComparison.RISCV64
