import Models.QuicNeedRISCV64
import Models.RISCV64Placement
import Requirements.QuicNeed

namespace Libp2p.QuicNeed.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def volatile : Register → Bool
  | .PC | .nextPC | .x5 | .x10 | .x12 => true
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
  input : Address
  output : Address
  available : Nat
  kind : Address
  size : Address
  count : Address

def Call.args (c : Call) : List (Address × Nat) :=
  [(c.input, c.size.toNat), (c.output, 8)]

def Readable (c : Call) (address : Address) (n : Nat) : Prop :=
  n = 8 ∧ ∃ offset : Nat, offset % 8 = 0 ∧ address = atByte c.input offset ∧ offset + n ≤ c.size.toNat

structure Boundary (c : Call) (p : Placement) (s : Machine) : Prop where
  codeValid : (⟨c.base, executableExtent⟩ : Region).Valid
  argValid : ∀ buffer ∈ c.args, (⟨buffer.1, buffer.2⟩ : Region).Valid
  argAligned : ∀ buffer ∈ c.args, buffer.1.toNat % 8 = 0
  initialPC : s.regs.get? .PC = some c.base
  initialReturn : s.regs.get? .x1 = some c.stop
  initialStack : ∃ sp, s.regs.get? .x2 = some (sp : Address) ∧ sp.toNat % 16 = 0
  valid : Valid c.available c.kind.toNat c.size.toNat c.count.toNat
  inputExtent : (⟨c.input, c.available⟩ : Region).Valid
  initialInput : s.regs.get? .x10 = some c.input
  initialOutput : s.regs.get? .x11 = some c.output
  kindValue : mappedBytes (p.view s) (c.input + 8) 8 = c.kind
  sizeValue : mappedBytes (p.view s) c.input 8 = c.size
  streamCount : c.kind = 7 → mappedBytes (p.view s) (c.input + 24) 8 = c.count
  sendCount : c.kind = 1 → mappedBytes (p.view s) (c.input + 56) 8 = c.count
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
  separateOutputInput : ∀ buffer ∈ c.args.take 1, ∀ i < buffer.2, ∀ j < 8,
    p.physical (atByte buffer.1 i) ≠ atByte (p.physical c.output) j
  separateOutputReturn : ∀ i < 2, ∀ j < 8,
    p.physical (atByte c.stop i) ≠ atByte (p.physical c.output) j

def callSites (c : Call) : List (Fin 27) :=
  (if c.kind = 1 then [0, 1, 2, 3, 4]
   else if c.kind = 7 then [0, 1, 2, 5, 6, 7, 8, 9, 10]
   else if c.kind = 2 then [0, 1, 2, 5, 6, 11, 12, 13, 14]
   else if c.kind = 3 then [0, 1, 2, 5, 6, 11, 12, 15, 16, 23]
   else if c.kind = 4 then [0, 1, 2, 5, 6, 11, 12, 15, 16, 17, 18, 23]
   else if c.kind = 5 then [0, 1, 2, 5, 6, 11, 12, 15, 16, 17, 18, 19, 20, 23]
   else [0, 1, 2, 5, 6, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22]) ++ [24, 25, 26]

def eventAt (c : Call) (site : Fin 27) : Observation :=
  let pc := sitePC c.base site
  ⟨pc, granulesAt pc (siteAt site).encoding,
    match site.val with
    | 0 => some (false, c.input + 8, 8)
    | 3 => some (false, c.input, 8)
    | 7 => some (false, c.input + 24, 8)
    | 24 => some (true, c.output, 8)
    | _ => none⟩

def callTrace (c : Call) : List Observation := (callSites c).map (eventAt c)

end Libp2p.QuicNeed.RISCV64
