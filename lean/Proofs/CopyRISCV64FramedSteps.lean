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

end Libp2p.Copy.RISCV64
