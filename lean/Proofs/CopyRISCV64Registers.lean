import Proofs.CopyRISCV64RAM

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM (run_read read_put_other read_put)
open Discv5.Baseline (Address)
abbrev Word := BitVec 64

inductive GPR where
  | count | destOffset | sourceOffset | descriptor | source | dest | mode | scratch | value
  deriving DecidableEq

def GPR.index : GPR → BitVec 5
  | .count => 5
  | .destOffset => 6
  | .sourceOffset => 7
  | .descriptor => 10
  | .source => 11
  | .dest => 12
  | .mode => 28
  | .scratch => 29
  | .value => 30

def GPR.reg : GPR → Register
  | .count => .x5
  | .destOffset => .x6
  | .sourceOffset => .x7
  | .descriptor => .x10
  | .source => .x11
  | .dest => .x12
  | .mode => .x28
  | .scratch => .x29
  | .value => .x30

def GPR.cast (r : GPR) : Word → RegisterType r.reg := by
  cases r <;> exact id

def GPR.get (r : GPR) (s : Machine) : Option Word :=
  match r with
  | .count => s.regs.get? .x5
  | .destOffset => s.regs.get? .x6
  | .sourceOffset => s.regs.get? .x7
  | .descriptor => s.regs.get? .x10
  | .source => s.regs.get? .x11
  | .dest => s.regs.get? .x12
  | .mode => s.regs.get? .x28
  | .scratch => s.regs.get? .x29
  | .value => s.regs.get? .x30

def GPR.set (r : GPR) (s : Machine) (v : Word) : Machine :=
  put s r.reg (r.cast v)

theorem GPR.regInjective {a b : GPR} (h : a.reg = b.reg) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

set_option linter.unusedSimpArgs false in
theorem GPR.read (r : GPR) {s : Machine} {v : Word} (known : r.get s = some v) :
    (rX_bits (.Regidx r.index)).run s = .ok v s := by
  have answer : (LeanRV64D.readReg r.reg).run s = .ok (r.cast v) s := by
    apply run_read
    cases r <;> exact known
  cases r <;>
    simp [GPR.index, GPR.reg, GPR.cast, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] at answer ⊢ <;>
      exact answer

theorem GPR.write (r : GPR) (s : Machine) (v : Word) :
    (wX_bits (.Regidx r.index) v).run s = .ok () (r.set s v) := by
  cases r <;> rfl

theorem GPR.getSet (r : GPR) (s : Machine) (v : Word) :
    r.get (r.set s v) = some v := by
  have h := read_put s r.reg (r.cast v)
  cases r <;> exact h

theorem GPR.getSetOther {r q : GPR} (apart : q ≠ r) (s : Machine) (v : Word) :
    q.get (r.set s v) = q.get s := by
  have h := read_put_other s r.reg q.reg (r.cast v) (fun eq => apart (GPR.regInjective eq))
  cases r <;> cases q <;> exact h

theorem GPR.getNext (r : GPR) (s : Machine) (pc : Address) :
    r.get (put s .nextPC pc) = r.get s := by
  cases r <;> apply read_put_other <;> decide

theorem GPR.getPC (r : GPR) (s : Machine) (pc : Address) :
    r.get (put s .PC pc) = r.get s := by
  cases r <;> apply read_put_other <;> decide

theorem GPR.setMem (r : GPR) (s : Machine) (v : Word) : (r.set s v).mem = s.mem := rfl

theorem GPR.setNextPC (r : GPR) (s : Machine) (v : Word) :
    (r.set s v).regs.get? .nextPC = s.regs.get? .nextPC := by
  unfold GPR.set
  apply read_put_other
  cases r <;> decide

theorem GPR.readStaged (r : GPR) {base : Address} {i : Index} {s : Machine} {v : Word}
    (known : r.get s = some v) : (rX_bits (.Regidx r.index)).run (staged base i s) =
      .ok v (staged base i s) :=
  r.read ((r.getNext s _).trans known)

structure CodeAt (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : Address)
    (i : Index) (s : Machine) : Prop where
  image : ImageMapped mapping base
  baseEven : base.toNat % 2 = 0
  compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s
  landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  pc : s.regs.get? .PC = some (sitePC base i)
  word : Discv5.RISCV64.LinuxRAM.OrdinaryRead mapping s (sitePC base i) 4 (.InstructionFetch ())
  lower : Discv5.RISCV64.LinuxRAM.OrdinaryRead mapping s (sitePC base i) 2 (.InstructionFetch ())
  higher : Discv5.RISCV64.LinuxRAM.OrdinaryRead mapping s (sitePC base i + 2#64) 2 (.InstructionFetch ())

theorem CodeAt.linear {mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping} {base : Address} {i : Index}
    {s : Machine} (code : CodeAt mapping base i s) (dst : GPR) (v : Word)
    (effect : (executeScalar (siteAt i).scalar).run (staged base i s) =
      .ok (.Retire_Success ()) (dst.set (staged base i s) v)) :
    Fetched base i s (put (dst.set (staged base i s) v) .PC (sequentialTarget base i)) := by
  apply fetchAndRetire code.image code.baseEven code.compressed code.landing code.pc
    code.word code.lower code.higher effect
  rw [dst.setNextPC]
  exact read_put _ .nextPC _

theorem binaryFetched {mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping} {base : Address} {i : Index}
    {s : Machine} (code : CodeAt mapping base i s) {left right dst : GPR}
    {op : Word → Word → Word} {x y : Word}
    (which : Binary i (.Regidx left.index) (.Regidx right.index) (.Regidx dst.index) op)
    (readLeft : left.get s = some x) (readRight : right.get s = some y) :
    Fetched base i s (put (dst.set (staged base i s) (op x y)) .PC (sequentialTarget base i)) :=
  code.linear dst _ (binaryEffect which (left.readStaged readLeft) (right.readStaged readRight) (dst.write _ _))

theorem immediateFetched {mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping} {base : Address} {i : Index}
    {s : Machine} (code : CodeAt mapping base i s) {src dst : GPR} {op : Word → Word} {v : Word}
    (which : Immediate i (.Regidx src.index) (.Regidx dst.index) op) (read : src.get s = some v) :
    Fetched base i s (put (dst.set (staged base i s) (op v)) .PC (sequentialTarget base i)) :=
  code.linear dst _ (immediateEffect which (src.readStaged read) (dst.write _ _))

theorem literalFetched {mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping} {base : Address} {i : Index}
    {s : Machine} (code : CodeAt mapping base i s) {dst : GPR} {op : Word → Word}
    (which : Immediate i (.Regidx 0) (.Regidx dst.index) op) :
    Fetched base i s (put (dst.set (staged base i s) (op 0)) .PC (sequentialTarget base i)) :=
  code.linear dst _ (immediateEffect which rfl (dst.write _ _))

end Libp2p.Copy.RISCV64
