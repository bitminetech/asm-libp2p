import Models.NoiseOutRISCV64
import Models.RISCV64Placement
import Requirements.NoiseOut

namespace Libp2p.NoiseOut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def volatile : Register → Bool
  | .PC | .nextPC | .x10 | .x13 | .x14 | .x15 => true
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
  connection : Address
  input : Address
  output : Address
  used : Address
  raw : Address
  request : Address
  flags : Address

def Call.args (c : Call) : List (Address × Nat) :=
  [(c.connection, 1680), (c.input, 8), (c.output, 8)]

def Call.lengths (c : Call) : Lengths :=
  ⟨c.used.toNat, c.raw.toNat⟩

def Call.transport (c : Call) : Bool := (c.flags &&& 64) != 0

def Readable (c : Call) (address : Address) (width : Nat) : Prop :=
  width = 8 ∧ (address = c.input ∨ address = c.connection + 152 ∨ address = c.connection + 8)

def Writable (c : Call) (address : Address) : Prop :=
  address = c.connection + 152 ∨ address = c.connection + 1624 ∨ address = c.output

structure Boundary (c : Call) (p : Placement) (s : Machine) : Prop where
  codeValid : (⟨c.base, executableExtent⟩ : Region).Valid
  argValid : ∀ buffer ∈ c.args, (⟨buffer.1, buffer.2⟩ : Region).Valid
  argAligned : ∀ buffer ∈ c.args, buffer.1.toNat % 8 = 0
  initialPC : s.regs.get? .PC = some c.base
  initialReturn : s.regs.get? .x1 = some c.stop
  initialStack : ∃ sp, s.regs.get? .x2 = some (sp : Address) ∧ sp.toNat % 16 = 0
  valid : Valid c.lengths
  initialConn : s.regs.get? .x10 = some c.connection
  initialInput : s.regs.get? .x11 = some c.input
  initialOutput : s.regs.get? .x12 = some c.output
  usedValue : mappedBytes (p.view s) (c.connection + 152) 8 = c.used
  rawValue : mappedBytes (p.view s) (c.connection + 1624) 8 = c.raw
  requestValue : mappedBytes (p.view s) c.input 8 = c.request
  flagsValue : mappedBytes (p.view s) (c.connection + 8) 8 = c.flags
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
  write : ∀ t, Stable p s t → ∀ a, Writable c a →
    VarintLength.RISCV64.OrdinaryWordWrite t a (p.physical a)
  contiguous : ∀ a, Writable c a → ∀ i < 8,
    p.physical (atByte a i) = atByte (p.physical a) i
  ordinary : ∀ a, Writable c a → ∀ i < 8, p.ordinary (atByte (p.physical a) i)
  separateCode : ∀ a, Writable c a → ∀ i < executableExtent, ∀ j < 8,
    p.physical (atByte c.base i) ≠ atByte (p.physical a) j
  separateReturn : ∀ a, Writable c a → ∀ i < 2, ∀ j < 8,
    p.physical (atByte c.stop i) ≠ atByte (p.physical a) j
  separateRead : ∀ a, Writable c a → ∀ other, Readable c other 8 → a ≠ other →
    ∀ i < 8, ∀ j < 8, p.physical (atByte other i) ≠ atByte (p.physical a) j
  separateWrite : ∀ a, Writable c a → ∀ other, Writable c other → a ≠ other →
    ∀ i < 8, ∀ j < 8, p.physical (atByte other i) ≠ atByte (p.physical a) j

def callSites (c : Call) : List (Fin 16) :=
  if c.request.toNat ≤ capacity - c.used.toNat then
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] ++ (if c.transport then [] else [10]) ++ [11, 12, 13]
  else [0, 1, 2, 3, 4, 14, 15]

def eventAt (c : Call) (site : Fin 16) : Observation :=
  let pc := sitePC c.base site
  ⟨pc, granulesAt pc (siteAt site).encoding,
    match site.val with
    | 0 => some (false, c.connection + 152, 8)
    | 1 => some (false, c.input, 8)
    | 6 => some (true, c.connection + 152, 8)
    | 7 => some (false, c.connection + 8, 8)
    | 10 => some (true, c.connection + 1624, 8)
    | 11 => some (true, c.output, 8)
    | _ => none⟩

def callTrace (c : Call) : List Observation := (callSites c).map (eventAt c)

end Libp2p.NoiseOut.RISCV64
