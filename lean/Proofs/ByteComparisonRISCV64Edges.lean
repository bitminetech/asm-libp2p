import Proofs.ByteComparisonRISCV64Retire
import Proofs.ByteComparisonRISCV64Scalar

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline (Address)
open Discv5.RISCV64.LinuxRAM

def redirect (base : Address) (i : Index) (target : Address) (s : Machine) : Machine :=
  put (put (staged base i s) .nextPC target) .PC target

theorem CodeAt.taken {mapping : LinuxMapping} {base x y : Address} {s : Machine}
    {i target : Index} {disp : BitVec 13} {left right : regidx}
    {pred : BitVec 64 → BitVec 64 → Prop} [Decidable (pred x y)]
    (code : CodeAt mapping base i s) (which : Branch i disp left right target pred)
    (readLeft : (rX_bits left).run (staged base i s) = .ok x (staged base i s))
    (readRight : (rX_bits right).run (staged base i s) = .ok y (staged base i s))
    (even : Sail.BitVec.access (sitePC base target) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run (staged base i s) = .ok true (staged base i s))
    (take : pred x y) : Fetched base i s (redirect base i (sitePC base target) s) := by
  have before : (staged base i s).regs.get? .PC = some (sitePC base i) :=
    (read_put_other s .nextPC .PC _ (by decide)).trans code.pc
  have effect := branchEffect which before readLeft readRight even compressed
  rw [if_pos take] at effect
  exact fetchAndRetire code.image code.baseEven code.compressed code.landing code.pc
    code.word code.lower code.higher effect (read_put _ _ _)

theorem CodeAt.fallthrough {mapping : LinuxMapping} {base x y : Address} {s : Machine}
    {i target : Index} {disp : BitVec 13} {left right : regidx}
    {pred : BitVec 64 → BitVec 64 → Prop} [Decidable (pred x y)]
    (code : CodeAt mapping base i s) (which : Branch i disp left right target pred)
    (readLeft : (rX_bits left).run (staged base i s) = .ok x (staged base i s))
    (readRight : (rX_bits right).run (staged base i s) = .ok y (staged base i s))
    (even : Sail.BitVec.access (sitePC base target) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run (staged base i s) = .ok true (staged base i s))
    (pass : ¬pred x y) :
    Fetched base i s (put (staged base i s) .PC (sequentialTarget base i)) := by
  have before : (staged base i s).regs.get? .PC = some (sitePC base i) :=
    (read_put_other s .nextPC .PC _ (by decide)).trans code.pc
  have effect := branchEffect which before readLeft readRight even compressed
  rw [if_neg pass] at effect
  exact code.linear effect (read_put _ _ _)

theorem CodeAt.binary {mapping : LinuxMapping} {base x y : Address} {s updated : Machine}
    {i : Index} {left right dst : regidx} {op : BitVec 64 → BitVec 64 → BitVec 64}
    (code : CodeAt mapping base i s) (which : Binary i left right dst op)
    (readLeft : (rX_bits left).run (staged base i s) = .ok x (staged base i s))
    (readRight : (rX_bits right).run (staged base i s) = .ok y (staged base i s))
    (write : (wX_bits dst (op x y)).run (staged base i s) = .ok () updated)
    (next : updated.regs.get? .nextPC = some (sequentialTarget base i)) :
    Fetched base i s (put updated .PC (sequentialTarget base i)) :=
  code.linear (binaryEffect which readLeft readRight write) next

theorem CodeAt.immediate {mapping : LinuxMapping} {base x : Address} {s updated : Machine}
    {i : Index} {src dst : regidx} {op : BitVec 64 → BitVec 64}
    (code : CodeAt mapping base i s) (which : Immediate i src dst op)
    (read : (rX_bits src).run (staged base i s) = .ok x (staged base i s))
    (write : (wX_bits dst (op x)).run (staged base i s) = .ok () updated)
    (next : updated.regs.get? .nextPC = some (sequentialTarget base i)) :
    Fetched base i s (put updated .PC (sequentialTarget base i)) :=
  code.linear (immediateEffect which read write) next

end Libp2p.ByteComparison.RISCV64
