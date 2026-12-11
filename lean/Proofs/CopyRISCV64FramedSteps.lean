import Proofs.CopyRISCV64Boundary

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

structure InvocationCode (p : Placement) (base : Address) (initial : Machine) : Prop where
  valid : (⟨base, executableExtent⟩ : Region).Valid
  image : ImageMapped (p.view initial) base
  even : base.toNat % 2 = 0

theorem Frame.fetchCode {p : Placement} {base : Address} {s t : Machine} {inputs : List Region}
    {output : Region} {i : Index} (frame : Frame p output s t)
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : t.regs.get? .PC = some (sitePC base i)) : CodeAt (p.view t) base i t :=
  frame.codeAt boundary code.valid code.image code.even pc

theorem Frame.readPayload {p : Placement} {base : Address} {s t : Machine} {inputs : List Region}
    {output : Region} {i : Index} (frame : Frame p output s t)
    (boundary : Boundary p s base inputs output) {address : Address} {width : Nat}
    (widthOK : width = 1 ∨ width = 8) (input : ∃ r ∈ inputs, Span r address width)
    (aligned : width = 8 → address.toNat % 8 = 0) :
    PayloadRead (p.view t) (Libp2p.Copy.RISCV64.staged base i t) address width := by
  have stagedFrame := frame.staged base i
  have grant := boundary.read _ stagedFrame.stable address width widthOK input aligned
  have memoryView : p.view (Libp2p.Copy.RISCV64.staged base i t) = p.view t := rfl
  refine ⟨boundary.readUnmasked _ stagedFrame.stable address width input, ?_,
    boundary.dataProfile _ stagedFrame.stable, aligned⟩
  rw [← memoryView]
  exact grant.ordinary

theorem Frame.load {p : Placement} {base address ptrValue : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {i : Index} (frame : Frame p output s t)
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : t.regs.get? .PC = some (sitePC base i))
    {ptr dst : GPR} {offset : BitVec 12} {unsigned : Bool} {width : Nat}
    (which : LoadSite i offset (.Regidx ptr.index) (.Regidx dst.index) unsigned width)
    (reg : ptr.get t = some ptrValue) (sum : ptrValue + sign_extend (m := 64) offset = address)
    (input : ∃ r ∈ inputs, Span r address width) (aligned : width = 8 → address.toNat % 8 = 0) :
    let v := extend_value unsigned (mappedBytes (p.view t) address width)
    let u := linearState base i dst v t
    Fetched base i t u ∧ Frame p output s u := by
  have read := frame.readPayload boundary (i := i) which.widthCases input aligned
  exact ⟨loadFetched (frame.fetchCode boundary code pc) which reg sum read.unmasked
    read.grant read.profile aligned, frame.linear _ _ _ _⟩

theorem Frame.immediate {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {i : Index} (frame : Frame p output s t)
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : t.regs.get? .PC = some (sitePC base i))
    {src dst : GPR} {op : Word → Word} {v : Word}
    (which : Immediate i (.Regidx src.index) (.Regidx dst.index) op) (reg : src.get t = some v) :
    Fetched base i t (linearState base i dst (op v) t) ∧
      Frame p output s (linearState base i dst (op v) t) :=
  ⟨immediateFetched (frame.fetchCode boundary code pc) which reg, frame.linear _ _ _ _⟩

theorem Frame.binary {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {i : Index} (frame : Frame p output s t)
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : t.regs.get? .PC = some (sitePC base i))
    {left right dst : GPR} {op : Word → Word → Word} {x y : Word}
    (which : Binary i (.Regidx left.index) (.Regidx right.index) (.Regidx dst.index) op)
    (lhs : left.get t = some x) (rhs : right.get t = some y) :
    Fetched base i t (linearState base i dst (op x y) t) ∧
      Frame p output s (linearState base i dst (op x y) t) :=
  ⟨binaryFetched (frame.fetchCode boundary code pc) which lhs rhs, frame.linear _ _ _ _⟩

theorem sitePC_even {base : Address} (even : base.toNat % 2 = 0) (i : Index) :
    Sail.BitVec.access (sitePC base i) 0 = 0#1 :=
  Libp2p.VarintLength.RISCV64.aligned_offset base even _ (site_bounds (siteMember i)).2.1

def fallthrough (base : Address) (i : Index) (s : Machine) : Machine :=
  put (staged base i s) .PC (sequentialTarget base i)

def testedState (base : Address) (i target : Index) (take : Bool) (s : Machine) : Machine :=
  if take then branchState base i target s else fallthrough base i s

@[simp] theorem testedState_get {base : Address} {i target : Index} {take : Bool} {s : Machine}
    {q : GPR} : q.get (testedState base i target take s) = q.get s := by
  cases take <;> simp [testedState, fallthrough, GPR.getPC, staged, GPR.getNext]

theorem Frame.tested {p : Placement} {output : Region} {s t : Machine}
    (frame : Frame p output s t) (base : Address) (i target : Index) (take : Bool) :
    Frame p output s (testedState base i target take t) := by
  cases take
  · exact (frame.staged base i).put .PC _ rfl
  · exact frame.branch base i target

theorem Frame.branchCompare {p : Placement} {base : Address} {s t : Machine} {inputs : List Region}
    {output : Region} {i target : Index} (frame : Frame p output s t)
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : t.regs.get? .PC = some (sitePC base i))
    {left right : GPR} {disp : BitVec 13} {pred : Word → Word → Prop} {x y : Word}
    [Decidable (pred x y)]
    (which : Branch i disp (.Regidx left.index) (.Regidx right.index) target pred)
    (lhs : left.get t = some x) (rhs : right.get t = some y) :
    let u := testedState base i target (decide (pred x y)) t
    Fetched base i t u ∧ Frame p output s u := by
  have actual := branchFetched (frame.fetchCode boundary code pc) which lhs rhs (sitePC_even code.even target)
    (boundary.profile _ (frame.staged base i).stable).1
  exact ⟨by simpa only [testedState, decide_eq_true_eq, branchState, fallthrough] using actual,
    frame.tested base i target _⟩

theorem Frame.branchCompareZero {p : Placement} {base : Address} {s t : Machine} {inputs : List Region}
    {output : Region} {i target : Index} (frame : Frame p output s t)
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : t.regs.get? .PC = some (sitePC base i))
    {left : GPR} {disp : BitVec 13} {pred : Word → Word → Prop} {x : Word}
    [Decidable (pred x 0)]
    (which : Branch i disp (.Regidx left.index) (.Regidx 0) target pred) (lhs : left.get t = some x) :
    let u := testedState base i target (decide (pred x 0)) t
    Fetched base i t u ∧ Frame p output s u := by
  have actual := branchZeroFetched (frame.fetchCode boundary code pc) which lhs (sitePC_even code.even target)
    (boundary.profile _ (frame.staged base i).stable).1
  exact ⟨by simpa only [testedState, decide_eq_true_eq, branchState, fallthrough] using actual,
    frame.tested base i target _⟩

theorem Frame.finish {p : Placement} {base target : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {i j : Index} {status : Word}
    (frame : Frame p output s t) (boundary : Boundary p s base inputs output)
    (code : InvocationCode p base s) (exit : Exit i j status)
    (pc : t.regs.get? .PC = some (sitePC base i))
    (link : t.regs.get? .x1 = some target) (even : Sail.BitVec.access target 0 = 0#1) :
    ∃ u, Run base [i, j] t u ∧ Frame p output s u ∧ u.regs.get? .PC = some target ∧
      GPR.descriptor.get u = some status ∧ u.mem = t.mem := by
  let middle := setStatus base i status t
  let u := RISCV64.put (RISCV64.put (Libp2p.Copy.RISCV64.staged base j middle) .nextPC target) .PC target
  have middleFrame : Frame p output s middle := frame.linear base i .descriptor status
  have middlePC : middle.regs.get? .PC = some (sitePC base j) := by
    unfold middle setStatus
    rw [read_put, exit.next]
  have profile := boundary.profile _ (middleFrame.staged base j).stable
  have statusStep : Fetched base i t middle := by
    have zero : (0 : Word) + status = status := by cases exit <;> decide
    have step := literalFetched (frame.fetchCode boundary code pc) exit.codeInstruction
    change Fetched base i t (setStatus base i (0 + status) t) at step
    rw [zero] at step
    exact step
  have returnStep := returnFetched (middleFrame.fetchCode boundary code middlePC) exit.returnInstruction
    ((setStatus_link base i status t).trans link) even profile.1 profile.2
  refine ⟨u, .step statusStep (.single returnStep),
    (((middleFrame.staged base j).put .nextPC target rfl).put .PC target rfl),
    read_put _ _ _, ?_, rfl⟩
  simp only [u, GPR.getPC, GPR.getNext, Libp2p.Copy.RISCV64.staged]
  exact linearState_get

end Libp2p.Copy.RISCV64
