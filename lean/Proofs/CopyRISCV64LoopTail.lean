import Proofs.CopyRISCV64Path

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline (Address)
open Discv5.RISCV64.LinuxRAM (LinuxMapping read_put)

def linearState (base : Address) (i : Index) (r : GPR) (v : Word) (s : Machine) : Machine :=
  put (r.set (staged base i s) v) .PC (sequentialTarget base i)

def branchState (base : Address) (i target : Index) (s : Machine) : Machine :=
  put (put (staged base i s) .nextPC (sitePC base target)) .PC (sitePC base target)

@[simp] theorem linearState_get {base : Address} {i : Index} {r : GPR} {v : Word} {s : Machine} :
    r.get (linearState base i r v s) = some v := by
  simp only [linearState, GPR.getPC, GPR.getSet]

@[simp] theorem linearState_getOther {base : Address} {i : Index} {r q : GPR} {v : Word}
    {s : Machine} (apart : q ≠ r) : q.get (linearState base i r v s) = q.get s := by
  simp only [linearState, GPR.getPC, GPR.getSetOther apart, staged, GPR.getNext]

@[simp] theorem branchState_get {base : Address} {i target : Index} {q : GPR} {s : Machine} :
    q.get (branchState base i target s) = q.get s := by
  simp only [branchState, GPR.getPC, staged, GPR.getNext]

inductive Tail : Index → Index → Index → Index → Index → Word → Word → Prop where
  | word : Tail 30 31 32 33 27 8 (-8)
  | byte : Tail 37 38 39 40 34 1 (-1)

theorem Tail.operations {a b c d head : Index} {width delta : Word}
    (tail : Tail a b c d head width delta) :
    Immediate a (.Regidx GPR.source.index) (.Regidx GPR.source.index) (· + width) ∧
    Immediate b (.Regidx GPR.dest.index) (.Regidx GPR.dest.index) (· + width) ∧
    Immediate c (.Regidx GPR.count.index) (.Regidx GPR.count.index) (· + delta) ∧
    JumpBack d head := by
  cases tail
  · exact ⟨.nextSourceWord, .nextDestWord, .countWord, .word⟩
  · exact ⟨.nextSourceByte, .nextDestByte, .countByte, .byte⟩

theorem iterationTail {mapping : LinuxMapping} {base : Address} {s : Machine}
    {a b c d head : Index} {width delta src dst remaining : Word}
    (tail : Tail a b c d head width delta)
    (source : GPR.source.get s = some src)
    (destination : GPR.dest.get s = some dst)
    (count : GPR.count.get s = some remaining)
    (first : CodeAt mapping base a s)
    (second : CodeAt mapping base b (linearState base a .source (src + width) s))
    (third : CodeAt mapping base c (linearState base b .dest (dst + width)
      (linearState base a .source (src + width) s)))
    (even : Sail.BitVec.access (sitePC base head) 0 = 0#1)
    (jumpReady :
      let afterC := linearState base c .count (remaining + delta)
        (linearState base b .dest (dst + width) (linearState base a .source (src + width) s))
      CodeAt mapping base d afterC ∧ (currentlyEnabled .Ext_Zca).run (staged base d afterC) =
        .ok true (staged base d afterC)) :
    ∃ t, t = branchState base d head (linearState base c .count (remaining + delta)
        (linearState base b .dest (dst + width) (linearState base a .source (src + width) s))) ∧
      Run base [a, b, c, d] s t ∧ t.regs.get? .PC = some (sitePC base head) ∧
      GPR.source.get t = some (src + width) ∧ GPR.dest.get t = some (dst + width) ∧
      GPR.count.get t = some (remaining + delta) ∧ t.mem = s.mem := by
  obtain ⟨aOp, bOp, cOp, dOp⟩ := tail.operations
  let afterA := linearState base a .source (src + width) s
  let afterB := linearState base b .dest (dst + width) afterA
  let afterC := linearState base c .count (remaining + delta) afterB
  obtain ⟨final, compressed⟩ := jumpReady
  have readB : GPR.dest.get afterA = some dst := by
    rw [linearState_getOther (by decide : GPR.dest ≠ GPR.source)]
    exact destination
  have readC : GPR.count.get afterB = some remaining := by
    rw [linearState_getOther (by decide : GPR.count ≠ GPR.dest),
      linearState_getOther (by decide : GPR.count ≠ GPR.source)]
    exact count
  have stepA := immediateFetched first aOp source
  have stepB := immediateFetched second bOp readB
  have stepC := immediateFetched third cOp readC
  have stepD := jumpFetched final dOp even compressed
  refine ⟨branchState base d head afterC, rfl, .step stepA (.step stepB (.step stepC (.single stepD))),
    read_put _ _ _, ?_, ?_, ?_, rfl⟩
  · simp only [branchState_get, afterC, afterB, afterA,
      linearState_getOther (by decide : GPR.source ≠ GPR.count),
      linearState_getOther (by decide : GPR.source ≠ GPR.dest), linearState_get]
  · simp only [branchState_get, afterC, afterB,
      linearState_getOther (by decide : GPR.dest ≠ GPR.count), linearState_get]
  · simp only [branchState_get, afterC, linearState_get]

end Libp2p.Copy.RISCV64
