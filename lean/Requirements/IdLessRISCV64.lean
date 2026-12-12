import Models.IdLessRISCV64
import Models.RISCV64Placement
import Reference.IdLess

namespace Libp2p.IdLess.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def volatile : Register → Bool
  | .PC | .nextPC | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 => true
  | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState

def Stable (p : Placement) (s t : Machine) : Prop := Kept s t ∧ RAMFrame p.ordinary s t

def Profile (s : Machine) : Prop :=
  (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
  (currentlyEnabled .Ext_Zicfilp).run s = .ok false s

def atByte (p : Address) (i : Nat) : Address := p + BitVec.ofNat 64 i

structure Call where
  base : Address
  stop : Address
  left : Address
  leftLength : Address
  right : Address
  rightLength : Address
  output : Address
  input : Input

def Call.args (c : Call) : List (Address × Nat) :=
  [(c.left, c.input.left.length), (c.leftLength, 8), (c.right, c.input.right.length),
   (c.rightLength, 8), (c.output, 8)]

inductive Readable (c : Call) : Address → Nat → Prop where
  | leftLength : Readable c c.leftLength 8
  | rightLength : Readable c c.rightLength 8
  | left (i : Fin c.input.left.length) : Readable c (atByte c.left i.val) 1
  | right (i : Fin c.input.right.length) : Readable c (atByte c.right i.val) 1

structure Boundary (c : Call) (p : Placement) (s : Machine) : Prop where
  codeValid : (⟨c.base, executableExtent⟩ : Region).Valid
  argValid : ∀ buffer ∈ c.args, (⟨buffer.1, buffer.2⟩ : Region).Valid
  argAligned : ∀ buffer ∈ c.args, buffer.1.toNat % 8 = 0
  initialPC : s.regs.get? .PC = some c.base
  initialReturn : s.regs.get? .x1 = some c.stop
  initialStack : ∃ sp, s.regs.get? .x2 = some (sp : Address) ∧ sp.toNat % 16 = 0
  initialLeft : s.regs.get? .x10 = some c.left
  initialLeftLength : s.regs.get? .x11 = some c.leftLength
  initialRight : s.regs.get? .x12 = some c.right
  initialRightLength : s.regs.get? .x13 = some c.rightLength
  initialOutput : s.regs.get? .x14 = some c.output
  leftLengthValue : mappedBytes (p.view s) c.leftLength 8 = BitVec.ofNat 64 c.input.left.length
  rightLengthValue : mappedBytes (p.view s) c.rightLength 8 = BitVec.ofNat 64 c.input.right.length
  leftByte : ∀ i : Fin c.input.left.length, mappedBytes (p.view s) (atByte c.left i.val) 1 =
    c.input.left[i].toBitVec
  rightByte : ∀ i : Fin c.input.right.length, mappedBytes (p.view s) (atByte c.right i.val) 1 =
    c.input.right[i].toBitVec
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, atByte c.base site.offset ≠ c.stop
  profile : ∀ t, Stable p s t → Profile t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨c.base, executableExtent⟩ a n → ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p s t → ∀ a n, Readable c a n →
    ReadAt (p.view t) t a (p.physical a) n (.Load .Data)
  readUnmasked : ∀ t, Stable p s t → ∀ a n, Readable c a n →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  writeOutput : ∀ t, Stable p s t →
    VarintLength.RISCV64.OrdinaryWordWrite t c.output (p.physical c.output)
  outputContiguous : ∀ i < 8, p.physical (atByte c.output i) = atByte (p.physical c.output) i
  ordinaryOutput : ∀ i < 8, p.ordinary (atByte (p.physical c.output) i)
  separateOutputCode : ∀ i < executableExtent, ∀ j < 8,
    p.physical (atByte c.base i) ≠ atByte (p.physical c.output) j
  separateOutputInput : ∀ buffer ∈ c.args.take 4, ∀ i < buffer.2, ∀ j < 8,
    p.physical (atByte buffer.1 i) ≠ atByte (p.physical c.output) j
  separateOutputReturn : ∀ i < 2, ∀ j < 8,
    p.physical (atByte c.stop i) ≠ atByte (p.physical c.output) j

def initialSites (c : Call) : List (Fin 22) :=
  if c.input.left.length < c.input.right.length then [0, 1, 2, 3, 4] else [0, 1, 2, 3, 4, 5]

def finishSites (less : Bool) : List (Fin 22) :=
  if less then [18, 19, 20, 21] else [16, 17, 19, 20, 21]

def loopSites (i : Nat) : List UInt8 → List UInt8 → List (Fin 22 × Nat)
  | x :: xs, y :: ys =>
    if x.toNat < y.toNat then ([6, 7, 8, 9, 10, 11] ++ finishSites true).map (·, i)
    else if y.toNat < x.toNat then ([6, 7, 8, 9, 10, 11, 12] ++ finishSites false).map (·, i)
    else [6, 7, 8, 9, 10, 11, 12, 13, 14].map (·, i) ++ loopSites (i + 1) xs ys
  | [], [] => ([6, 15] ++ finishSites false).map (·, i)
  | [], _ :: _ => ([6, 15] ++ finishSites true).map (·, i)
  | _ :: _, [] => ([6, 15] ++ finishSites false).map (·, i)

def eventAt (c : Call) (site : Fin 22 × Nat) : Observation :=
  let pc := sitePC c.base site.1
  ⟨pc, granulesAt pc (siteAt site.1).encoding,
    match site.1.val with
    | 0 => some (false, c.leftLength, 8)
    | 1 => some (false, c.rightLength, 8)
    | 7 => some (false, atByte c.left site.2, 1)
    | 8 => some (false, atByte c.right site.2, 1)
    | 19 => some (true, c.output, 8)
    | _ => none⟩

def callTrace (c : Call) : List Observation :=
  ((initialSites c).map (·, 0) ++ loopSites 0 c.input.left c.input.right).map (eventAt c)

end Libp2p.IdLess.RISCV64
