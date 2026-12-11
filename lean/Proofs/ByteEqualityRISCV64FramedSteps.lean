import Proofs.ByteEqualityRISCV64LocalPath

namespace Libp2p.ByteEquality.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Libp2p.Copy.RISCV64 (GPR Word PayloadRead linearState_get)
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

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
    PayloadRead (p.view t) (Libp2p.ByteEquality.RISCV64.staged base i t) address width := by
  have stagedFrame := frame.staged base i
  have grant := boundary.read _ stagedFrame.stable address width widthOK input aligned
  have memoryView : p.view (Libp2p.ByteEquality.RISCV64.staged base i t) = p.view t := rfl
  refine ⟨boundary.readUnmasked _ stagedFrame.stable address width input, ?_,
    boundary.dataProfile _ stagedFrame.stable, aligned⟩
  rw [← memoryView]
  exact grant.ordinary

theorem Frame.load {p : Placement} {base address ptrValue : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {i : Index} (frame : Frame p output s t)
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : t.regs.get? .PC = some (sitePC base i))
    {dst : GPR} {offset : BitVec 12} (which : LoadSite i offset (.Regidx dst.index))
    (reg : GPR.descriptor.get t = some ptrValue) (sum : ptrValue + sign_extend (m := 64) offset = address)
    (input : ∃ r ∈ inputs, Span r address 8) (aligned : address.toNat % 8 = 0)
    (permitted : volatile dst.reg = true) :
    let v := extend_value false (mappedBytes (p.view t) address 8)
    let u := linearState base i dst v t
    LocalAt p base inputs output i t u ∧ Frame p output s u :=
  ⟨(frame.context boundary code).localLoad boundary pc which reg sum input aligned,
    frame.linear _ _ _ _ permitted⟩

theorem Frame.immediate {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {i : Index} (frame : Frame p output s t)
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : t.regs.get? .PC = some (sitePC base i))
    {src dst : GPR} {op : Word → Word} {v : Word}
    (which : Immediate i (.Regidx src.index) (.Regidx dst.index) op) (reg : src.get t = some v) (permitted : volatile dst.reg = true) :
    LocalAt p base inputs output i t (linearState base i dst (op v) t) ∧
      Frame p output s (linearState base i dst (op v) t) :=
  ⟨(frame.context boundary code).localImmediate boundary pc which reg, frame.linear _ _ _ _ permitted⟩

theorem Frame.binary {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {i : Index} (frame : Frame p output s t)
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : t.regs.get? .PC = some (sitePC base i))
    {left right dst : GPR} {op : Word → Word → Word} {x y : Word}
    (which : Binary i (.Regidx left.index) (.Regidx right.index) (.Regidx dst.index) op)
    (lhs : left.get t = some x) (rhs : right.get t = some y) (permitted : volatile dst.reg = true) :
    LocalAt p base inputs output i t (linearState base i dst (op x y) t) ∧
      Frame p output s (linearState base i dst (op x y) t) :=
  ⟨(frame.context boundary code).localBinary boundary pc which lhs rhs, frame.linear _ _ _ _ permitted⟩

theorem Frame.branchCompare {p : Placement} {base : Address} {s t : Machine} {inputs : List Region}
    {output : Region} {i target : Index} (frame : Frame p output s t)
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : t.regs.get? .PC = some (sitePC base i))
    {left right : GPR} {disp : BitVec 13} {pred : Word → Word → Prop} {x y : Word}
    [Decidable (pred x y)]
    (which : Branch i disp (.Regidx left.index) (.Regidx right.index) target pred)
    (lhs : left.get t = some x) (rhs : right.get t = some y) :
    let u := testedState base i target (decide (pred x y)) t
    LocalAt p base inputs output i t u ∧ Frame p output s u := by
  exact ⟨(frame.context boundary code).localCompare boundary pc which lhs rhs,
    frame.tested base i target _⟩

theorem Frame.branchCompareZero {p : Placement} {base : Address} {s t : Machine} {inputs : List Region}
    {output : Region} {i target : Index} (frame : Frame p output s t)
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : t.regs.get? .PC = some (sitePC base i))
    {left : GPR} {disp : BitVec 13} {pred : Word → Word → Prop} {x : Word}
    [Decidable (pred x 0)]
    (which : Branch i disp (.Regidx left.index) (.Regidx 0) target pred) (lhs : left.get t = some x) :
    let u := testedState base i target (decide (pred x 0)) t
    LocalAt p base inputs output i t u ∧ Frame p output s u := by
  exact ⟨(frame.context boundary code).localCompareZero boundary pc which lhs,
    frame.tested base i target _⟩

theorem Frame.finish {p : Placement} {base target : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {i j : Index} {status : Word}
    (frame : Frame p output s t) (boundary : Boundary p s base inputs output)
    (code : InvocationCode p base s) (exit : Exit i j status)
    (pc : t.regs.get? .PC = some (sitePC base i))
    (link : t.regs.get? .x1 = some target) (even : Sail.BitVec.access target 0 = 0#1) :
    ∃ u, LocalRun p base inputs output [i, j] t u ∧ Frame p output s u ∧ u.regs.get? .PC = some target ∧
      GPR.descriptor.get u = some status ∧ u.mem = t.mem := by
  let middle := setStatus base i status t
  let u := Discv5.RISCV64.LinuxRAM.put (Discv5.RISCV64.LinuxRAM.put (Libp2p.ByteEquality.RISCV64.staged base j middle) .nextPC target) .PC target
  have middleFrame : Frame p output s middle := frame.linear base i .descriptor status rfl
  have middlePC : middle.regs.get? .PC = some (sitePC base j) := by
    unfold middle setStatus
    rw [read_put, exit.next]
  have statusStep : LocalAt p base inputs output i t middle := by
    have zero : (0 : Word) + status = status := by cases exit <;> decide
    have step := (frame.context boundary code).localLiteral boundary pc exit.codeInstruction
    change LocalAt p base inputs output i t (setStatus base i (0 + status) t) at step
    rw [zero] at step
    exact step
  have returnStep := (middleFrame.context boundary code).localReturn boundary middlePC exit.returnInstruction
    ((setStatus_link base i status t).trans link) even
  refine ⟨u, .step statusStep (.single returnStep),
    (((middleFrame.staged base j).put .nextPC target rfl).put .PC target rfl),
    read_put _ _ _, ?_, rfl⟩
  simp [u, middle, setStatus, Libp2p.ByteEquality.RISCV64.staged, GPR.getPC, GPR.getNext, GPR.getSet]

@[simp] theorem linearGet (base : Address) (i : Index) (r : GPR) (v : Word) (s : Machine) :
    r.get (linearState base i r v s) = some v := by
  simp [linearState, GPR.getPC, GPR.getSet]

theorem linearOther {r q : GPR} (apart : q ≠ r) (base : Address) (i : Index) (v : Word) (s : Machine) :
    q.get (linearState base i r v s) = q.get s := by
  simp [linearState, staged, GPR.getPC, GPR.getNext, GPR.getSetOther apart]

theorem linearPC {base : Address} {i j : Index} {r : GPR} {v : Word} {s : Machine}
    (next : sequentialTarget base i = sitePC base j) :
    (linearState base i r v s).regs.get? .PC = some (sitePC base j) := by
  unfold linearState
  rw [read_put, next]

theorem Frame.payload {p : Placement} {base address : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {i : Index} {src dst : GPR}
    (frame : Frame p output s t) (boundary : Boundary p s base inputs output)
    (code : InvocationCode p base s) (pc : t.regs.get? .PC = some (sitePC base i))
    (which : PayloadLoadSite i (.Regidx src.index) (.Regidx dst.index))
    (reg : src.get t = some address) (readable : ∃ r ∈ inputs, Span r address 1)
    (permitted : volatile dst.reg = true) :
    let next := linearState base i dst (extend_value true (mappedBytes (p.view t) address 1)) t
    LocalAt p base inputs output i t next ∧ Frame p output s next :=
  ⟨(frame.context boundary code).localPayload boundary pc which reg readable, frame.linear _ _ _ _ permitted⟩

theorem Frame.literal {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {i : Index} {dst : GPR} {op : Word → Word}
    (frame : Frame p output s t) (boundary : Boundary p s base inputs output)
    (code : InvocationCode p base s) (pc : t.regs.get? .PC = some (sitePC base i))
    (which : Immediate i (.Regidx 0) (.Regidx dst.index) op) (permitted : volatile dst.reg = true) :
    LocalAt p base inputs output i t (linearState base i dst (op 0) t) ∧
      Frame p output s (linearState base i dst (op 0) t) :=
  ⟨(frame.context boundary code).localLiteral boundary pc which, frame.linear _ _ _ _ permitted⟩

theorem Frame.result {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {x : Word}
    (frame : Frame p output s t) (boundary : Boundary p s base inputs output)
    (code : InvocationCode p base s) (pc : t.regs.get? .PC = some (sitePC base 25))
    (known : GPR.mode.get t = some x) :
    let next := linearState base 25 .mode (if x = 0 then 1 else 0) t
    LocalAt p base inputs output 25 t next ∧ Frame p output s next :=
  ⟨(frame.context boundary code).localResult boundary pc known, frame.linear _ _ _ _ rfl⟩

end Libp2p.ByteEquality.RISCV64
