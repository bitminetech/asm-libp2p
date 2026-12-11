import Proofs.ByteEqualityRISCV64FramedSteps

namespace Libp2p.ByteEquality.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (GPR Word DataAccess)

theorem loadAccess {i : Index} {offset : BitVec 12} {dst : regidx}
    {s : Machine} {job : Address} (which : LoadSite i offset dst)
    (arg : GPR.descriptor.get s = some job) :
    accessAt s i = [descriptorAccess job offset] := by
  have reg : (rX_bits (.Regidx 10)).run s = .ok job s := GPR.descriptor.read arg
  cases which <;> unfold accessAt <;>
    simp only [show (siteAt (0 : Index)).scalar = .LOAD (0, .Regidx 10, .Regidx 5, false, 8) from rfl,
      show (siteAt (1 : Index)).scalar = .LOAD (8, .Regidx 10, .Regidx 6, false, 8) from rfl,
      show (siteAt (4 : Index)).scalar = .LOAD (32, .Regidx 10, .Regidx 7, false, 8) from rfl,
      show (siteAt (7 : Index)).scalar = .LOAD (16, .Regidx 10, .Regidx 5, false, 8) from rfl,
      show (siteAt (8 : Index)).scalar = .LOAD (24, .Regidx 10, .Regidx 6, false, 8) from rfl,
      reg, descriptorAccess] <;> rfl

theorem Frame.descriptorStep {p : Placement} {base job : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {i : Index} {dst : GPR} {offset : BitVec 12}
    (frame : Frame p output s t) (boundary : Boundary p s base inputs output)
    (code : InvocationCode p base s) (pc : t.regs.get? .PC = some (sitePC base i))
    (which : LoadSite i offset (.Regidx dst.index)) (arg : GPR.descriptor.get t = some job)
    (reads : DescriptorReads inputs job) (covered : offset ∈ [0, 8, 16, 24, 32])
    (permitted : volatile dst.reg = true) (same : t.mem = s.mem) :
    let next := linearState base i dst (descriptorWord p s job offset) t
    LocalLog p base inputs output [i] [(sitePC base i, [descriptorAccess job offset])] t next ∧
      Frame p output s next := by
  have present := reads offset covered
  have view : p.view t = p.view s := by
    cases t
    cases s
    simp_all [Placement.view]
  have pair := frame.load boundary code pc which arg rfl present.1 present.2 permitted
  change LocalAt p base inputs output i t (linearState base i dst (descriptorWord p t job offset) t) ∧
    Frame p output s (linearState base i dst (descriptorWord p t job offset) t) at pair
  unfold descriptorWord at pair ⊢
  rw [view] at pair
  exact ⟨LocalLog.single pair.1 (loadAccess which arg), pair.2⟩

theorem testedRegisters {base : Address} {i j : Index} {take : Bool} {s : Machine} (r : GPR) :
    r.get (testedState base i j take s) = r.get s := by
  cases take <;> simp [testedState, branchState, fallthrough, Libp2p.ByteEquality.RISCV64.staged,
    GPR.getPC, GPR.getNext]

theorem testedMemory {base : Address} {i j : Index} {take : Bool} {s : Machine} :
    (testedState base i j take s).mem = s.mem := by
  cases take <;> rfl

theorem testedPC {base : Address} {i taken next : Index} {s : Machine} {yes : Bool}
    (sequential : sequentialTarget base i = sitePC base next) :
    (testedState base i taken yes s).regs.get? .PC = some (sitePC base (if yes then taken else next)) := by
  cases yes <;> simp [testedState, branchState, fallthrough, read_put, sequential]

end Libp2p.ByteEquality.RISCV64
