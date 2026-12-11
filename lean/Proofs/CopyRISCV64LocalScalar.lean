import Proofs.CopyRISCV64LocalTransfer

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem Context.localImmediate {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {i : Index} (context : Context p base s t)
    (boundary : Boundary p s base inputs output)
    (pc : t.regs.get? .PC = some (sitePC base i)) {src dst : GPR} {op : Word → Word} {v : Word}
    (which : Immediate i (.Regidx src.index) (.Regidx dst.index) op) (reg : src.get t = some v) :
    LocalAt p base inputs output i t (linearState base i dst (op v) t) :=
  ⟨immediateFetched (context.codeAt boundary pc) which reg,
    fun peer safe => immediateFetched ((context.peer peer safe).codeAt boundary
      (show (applyPeer t peer).regs.get? .PC = _ from pc)) which
      (show src.get (applyPeer t peer) = _ from reg)⟩

theorem Context.localLiteral {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {i : Index} (context : Context p base s t)
    (boundary : Boundary p s base inputs output)
    (pc : t.regs.get? .PC = some (sitePC base i)) {dst : GPR} {op : Word → Word}
    (which : Immediate i (.Regidx 0) (.Regidx dst.index) op) :
    LocalAt p base inputs output i t (linearState base i dst (op 0) t) :=
  ⟨literalFetched (context.codeAt boundary pc) which,
    fun peer safe => literalFetched ((context.peer peer safe).codeAt boundary
      (show (applyPeer t peer).regs.get? .PC = _ from pc)) which⟩

theorem Context.localBinary {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {i : Index} (context : Context p base s t)
    (boundary : Boundary p s base inputs output)
    (pc : t.regs.get? .PC = some (sitePC base i)) {left right dst : GPR} {op : Word → Word → Word} {x y : Word}
    (which : Binary i (.Regidx left.index) (.Regidx right.index) (.Regidx dst.index) op)
    (lhs : left.get t = some x) (rhs : right.get t = some y) :
    LocalAt p base inputs output i t (linearState base i dst (op x y) t) :=
  ⟨binaryFetched (context.codeAt boundary pc) which lhs rhs,
    fun peer safe => binaryFetched ((context.peer peer safe).codeAt boundary
      (show (applyPeer t peer).regs.get? .PC = _ from pc)) which
      (show left.get (applyPeer t peer) = _ from lhs) (show right.get (applyPeer t peer) = _ from rhs)⟩

theorem Context.localJump {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {i j : Index} (context : Context p base s t)
    (boundary : Boundary p s base inputs output) (pc : t.regs.get? .PC = some (sitePC base i))
    (which : JumpBack i j) :
    LocalAt p base inputs output i t (branchState base i j t) := by
  have run {before : Machine} (current : Context p base s before)
      (atPC : before.regs.get? .PC = some (sitePC base i)) :
      Fetched base i before (branchState base i j before) :=
    jumpFetched (current.codeAt boundary atPC) which (sitePC_even current.even j)
      (boundary.profile _ (current.stable.put .nextPC _ rfl)).1
  exact ⟨run context pc, fun peer safe => run (context.peer peer safe)
    (show (applyPeer t peer).regs.get? .PC = _ from pc)⟩

theorem Context.localReturn {p : Placement} {base target : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {i : Index} (context : Context p base s t)
    (boundary : Boundary p s base inputs output) (pc : t.regs.get? .PC = some (sitePC base i))
    (which : Return i) (link : t.regs.get? .x1 = some target)
    (even : Sail.BitVec.access target 0 = 0#1) :
    LocalAt p base inputs output i t (put (put (staged base i t) .nextPC target) .PC target) := by
  have run {before : Machine} (current : Context p base s before)
      (atPC : before.regs.get? .PC = some (sitePC base i))
      (known : before.regs.get? .x1 = some target) :
      Fetched base i before (put (put (staged base i before) .nextPC target) .PC target) := by
    have profile := boundary.profile (staged base i before) (current.stable.put .nextPC (sequentialTarget base i) rfl)
    exact returnFetched (current.codeAt boundary atPC) which known even profile.1 profile.2
  exact ⟨run context pc link, fun peer safe => run (context.peer peer safe)
    (show (applyPeer t peer).regs.get? .PC = _ from pc) (show (applyPeer t peer).regs.get? .x1 = _ from link)⟩

end Libp2p.Copy.RISCV64
