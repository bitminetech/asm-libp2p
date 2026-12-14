import Models.HashRISCV64
import Models.RISCV64Placement
import Reference.Hash

namespace Libp2p.Hash.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def volatile : Register → Bool
  | .PC | .nextPC | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 => true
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
  (currentlyEnabled .Ext_Zicfilp).run s = .ok false s ∧
  (currentlyEnabled .Ext_M).run s = .ok true s ∧
  ∃ hint, (currentlyEnabled .Ext_Zmmul).run s = .ok hint s

def atByte (p : Address) (i : Nat) : Address := p + BitVec.ofNat 64 i

structure Call where
  base : Address
  stop : Address
  bytes : Address
  count : Address
  output : Address
  input : List UInt8

def Call.args (c : Call) : List (Address × Nat) :=
  [(c.bytes, c.input.length), (c.count, 8), (c.output, 8)]

inductive Readable (c : Call) : Address → Nat → Prop where
  | count : Readable c c.count 8
  | byte (i : Fin c.input.length) : Readable c (atByte c.bytes i.val) 1

structure Boundary (c : Call) (p : Placement) (s : Machine) : Prop where
  countFit : c.input.length < 2^64
  codeValid : (⟨c.base, executableExtent⟩ : Region).Valid
  argValid : ∀ buffer ∈ c.args, (⟨buffer.1, buffer.2⟩ : Region).Valid
  argAligned : ∀ buffer ∈ c.args, buffer.1.toNat % 8 = 0
  initialPC : s.regs.get? .PC = some c.base
  initialReturn : s.regs.get? .x1 = some c.stop
  initialStack : ∃ sp, s.regs.get? .x2 = some (sp : Address) ∧ sp.toNat % 16 = 0
  initialBytes : s.regs.get? .x10 = some c.bytes
  initialCount : s.regs.get? .x11 = some c.count
  initialOutput : s.regs.get? .x12 = some c.output
  countValue : mappedBytes (p.view s) c.count 8 = BitVec.ofNat 64 c.input.length
  byteValue : ∀ i : Fin c.input.length, mappedBytes (p.view s) (atByte c.bytes i.val) 1 =
    c.input[i].toBitVec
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
  separateOutputInput : ∀ buffer ∈ c.args.take 2, ∀ i < buffer.2, ∀ j < 8,
    p.physical (atByte buffer.1 i) ≠ atByte (p.physical c.output) j
  separateOutputReturn : ∀ i < 2, ∀ j < 8,
    p.physical (atByte c.stop i) ≠ atByte (p.physical c.output) j

def initialSites : List (Fin 22) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

def loopSites (i : Nat) : Nat → List (Fin 22 × Nat)
  | 0 => [12, 19, 20, 21].map (·, i)
  | n + 1 => [12, 13, 14, 15, 16, 17, 18].map (·, i) ++ loopSites (i + 1) n

def eventAt (c : Call) (site : Fin 22 × Nat) : Observation :=
  let pc := sitePC c.base site.1
  ⟨pc, granulesAt pc (siteAt site.1).encoding,
    match site.1.val with
    | 0 => some (false, c.count, 8)
    | 13 => some (false, atByte c.bytes site.2, 1)
    | 19 => some (true, c.output, 8)
    | _ => none⟩

def callTrace (c : Call) : List Observation :=
  (initialSites.map (·, 0) ++ loopSites 0 c.input.length).map (eventAt c)

end Libp2p.Hash.RISCV64
