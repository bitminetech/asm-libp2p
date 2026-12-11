import Proofs.ByteComparisonRISCV64Reference
import Proofs.ByteComparisonRISCV64LocalMemory

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (GPR UserRAM)
open ByteEquality.RISCV64 (descriptorWord)

abbrev jobAddress (job : Address) (offset : BitVec 12) : Address :=
  job + sign_extend (m := 64) offset

inductive JobLoad : Index → BitVec 12 → GPR → Prop where
  | leftCount : JobLoad 2 32 .count
  | rightCount : JobLoad 3 40 .destOffset
  | leftExtent : JobLoad 5 0 .sourceOffset
  | leftOffset : JobLoad 6 8 .mode
  | rightExtent : JobLoad 10 16 .sourceOffset
  | rightOffset : JobLoad 11 24 .mode

theorem JobLoad.site {i : Index} {offset : BitVec 12} {dst : GPR}
    (which : JobLoad i offset dst) : LoadSite i (.Regidx 10) offset (.Regidx dst.index) := by
  cases which
  · exact .leftLength
  · exact .rightLength
  · exact .leftExtent
  · exact .leftOffset
  · exact .rightExtent
  · exact .rightOffset

theorem JobLoad.volatile {i : Index} {offset : BitVec 12} {dst : GPR}
    (which : JobLoad i offset dst) : localRegister dst.reg = true := by
  cases which <;> rfl

def linearState (base : Address) (i : Index) (s : Machine) (dst : GPR) (value : Address) : Machine :=
  put (dst.set (staged base i s) value) .PC (sequentialTarget base i)

structure DescriptorAccess (p : Placement) (initial : Machine) (job : Address) : Prop where
  grant : ∀ t, Stable p initial t → ∀ offset : BitVec 12, offset ∈ [0, 8, 16, 24, 32, 40] →
    ReadAt (p.view t) t (jobAddress job offset) (p.physical (jobAddress job offset)) 8 (.Load .Data)
  unmasked : ∀ t, Stable p initial t → ∀ offset : BitVec 12, offset ∈ [0, 8, 16, 24, 32, 40] →
    (transform_effective_address (.Virtaddr (jobAddress job offset)) (.Load .Data)).run t =
      .ok (.Virtaddr (jobAddress job offset)) t
  aligned : ∀ offset : BitVec 12, offset ∈ [0, 8, 16, 24, 32, 40] →
    (jobAddress job offset).toNat % 8 = 0
  span : ∀ offset : BitVec 12, offset ∈ [0, 8, 16, 24, 32, 40] →
    Span ⟨job, 48⟩ (jobAddress job offset) 8
  profile : ∀ t, Stable p initial t → UserRAM t

theorem JobLoad.member {i : Index} {offset : BitVec 12} {dst : GPR}
    (which : JobLoad i offset dst) : offset ∈ ([0, 8, 16, 24, 32, 40] : List (BitVec 12)) := by
  cases which <;> decide

set_option Elab.async false
set_option maxRecDepth 4000
theorem descriptorFetch {p : Placement} {base job : Address} {i : Index} {offset : BitVec 12}
    {dst : GPR} {s t : Machine} {writes : List Region}
    (frame : Frame p writes s t) (access : DescriptorAccess p s job) (which : JobLoad i offset dst)
    (code : CodeAt (p.view t) base i t) (arg : GPR.descriptor.get t = some job) :
    let u := linearState base i t dst (descriptorWord p t job offset)
    Fetched base i t u ∧ Frame p writes s u := by
  intro u
  let stagedState := staged base i t
  have stable := (frame.stage base i).stable
  have eligible := which.member
  have grant := (access.grant stagedState stable offset eligible).ordinary
  have unm := access.unmasked stagedState stable offset eligible
  have held := readStaged GPR.descriptor (base := base) (i := i) arg
  have next : (dst.set stagedState (descriptorWord p t job offset)).regs.get? .nextPC =
      some (sequentialTarget base i) :=
    (dst.setNextPC _ _).trans (read_put _ _ _)
  have fetched : Fetched base i t u := loadFetched code which.site held rfl unm grant
    (access.profile _ stable) (access.aligned offset eligible) (dst.write _ _) next
  have siteReg : Frame p writes s (dst.set stagedState (descriptorWord p t job offset)) :=
    (frame.stage base i).trans (Frame.putLocal p writes _ dst.reg which.volatile _)
  exact ⟨fetched, siteReg.trans (Frame.putLocal p writes _ .PC rfl _)⟩


theorem descriptorLocal {p : Placement} {base job : Address} {i : Index} {offset : BitVec 12}
    {dst : GPR} {s t : Machine} {writes regions : List Region}
    (ctx : Context p base s t) (boundary : Boundary p s base writes)
    (access : DescriptorAccess p s job) (which : JobLoad i offset dst)
    (registered : (⟨job, 48⟩ : Region) ∈ regions) (span : Span ⟨job, 48⟩ (jobAddress job offset) 8)
    (pc : t.regs.get? .PC = some (sitePC base i)) (arg : GPR.descriptor.get t = some job) :
    LocalAt p base regions i t (linearState base i t dst (descriptorWord p t job offset)) := by
  have grant : ReadGrant p s (jobAddress job offset) :=
    ⟨fun u stable => access.grant u stable offset which.member,
      fun u stable => access.unmasked u stable offset which.member,
      access.profile, access.aligned offset which.member⟩
  have source (u : Machine) (same : u.regs = t.regs) :
      (rX_bits (.Regidx 10)).run (staged base i u) = .ok job (staged base i u) :=
    readStaged GPR.descriptor (by simpa only [GPR.get, same] using arg)
  have other : (.nextPC : Register) ≠ dst.reg := by cases dst <;> decide
  exact ctx.localLoad boundary pc which.site registered span grant rfl source dst.cast
    (descriptorWord p t job offset) rfl (fun u => dst.write u _) other

end Libp2p.ByteComparison.RISCV64

