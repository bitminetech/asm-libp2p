import Models.EventRoomRISCV64
import Models.RISCV64Placement
import Requirements.EventRoom

namespace Libp2p.EventRoom.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def volatile : Register → Bool
  | .PC | .nextPC | .x10 | .x13 | .x14 | .x15 | .x16 | .x17 => true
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
  state : Address
  input : Address
  output : Address
  available : Nat
  kind : Address
  size : Address
  count : Address
  stateSize : Address
  peerStart : Address
  peers : Address
  quicOffset : Address
  quicSize : Address
  quicUsed : Address

def Call.queue (c : Call) : Address := c.state + c.quicOffset

def Call.fields (c : Call) : Input :=
  ⟨c.kind.toNat, c.size.toNat, c.count.toNat, c.peers.toNat, c.quicSize.toNat, c.quicUsed.toNat⟩

abbrev Call.enough (c : Call) : Prop := c.quicUsed.toNat + c.size.toNat ≤ quicEventCapacity

def Call.args (c : Call) : List (Address × Nat) :=
  [(c.state, c.stateSize.toNat), (c.input, c.size.toNat), (c.output, 8)]

def Readable (c : Call) (address : Address) (n : Nat) : Prop :=
  n = 8 ∧ ∃ offset : Nat, offset % 8 = 0 ∧
    ((address = atByte c.state offset ∧ offset + n ≤ c.stateSize.toNat) ∨
     (address = atByte c.input offset ∧ offset + n ≤ c.size.toNat))

structure Boundary (c : Call) (p : Placement) (s : Machine) : Prop where
  codeValid : (⟨c.base, executableExtent⟩ : Region).Valid
  argValid : ∀ buffer ∈ c.args, (⟨buffer.1, buffer.2⟩ : Region).Valid
  argAligned : ∀ buffer ∈ c.args, buffer.1.toNat % 8 = 0
  initialPC : s.regs.get? .PC = some c.base
  initialReturn : s.regs.get? .x1 = some c.stop
  initialStack : ∃ sp, s.regs.get? .x2 = some (sp : Address) ∧ sp.toNat % 16 = 0
  valid : Valid c.available c.stateSize.toNat c.peerStart.toNat c.quicOffset.toNat c.fields
  inputExtent : (⟨c.input, c.available⟩ : Region).Valid
  initialState : s.regs.get? .x10 = some c.state
  initialInput : s.regs.get? .x11 = some c.input
  initialOutput : s.regs.get? .x12 = some c.output
  kindValue : mappedBytes (p.view s) (c.input + 8) 8 = c.kind
  sizeValue : c.kind = 24 → mappedBytes (p.view s) c.input 8 = c.size
  receivedValue : c.kind = 4 → mappedBytes (p.view s) (c.input + 24) 8 = c.count
  peersValue : c.kind = 21 → mappedBytes (p.view s) (c.state + 1336) 8 = c.peers
  quicOffsetValue : c.kind = 24 → mappedBytes (p.view s) (c.state + 1504) 8 = c.quicOffset
  quicSizeValue : c.kind = 24 → mappedBytes (p.view s) c.queue 8 = c.quicSize
  quicUsedValue : c.kind = 24 → mappedBytes (p.view s) (c.queue + 16) 8 = c.quicUsed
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

def callSites (c : Call) : List (Fin 39) :=
  [0, 1, 2] ++
    (if c.kind = 24 then [3, 4, 5, 6, 7, 8, 9, 10] ++
      (if c.enough then [13, 14] else [11, 12]) else
      [15, 16] ++ (if c.kind = 4 then [17, 18, 19, 20] else
        [21, 22] ++ (if c.kind = 21 then [23, 24, 25, 26] else
          [27, 28] ++ (if c.kind = 6 then [35] else
            [29, 30] ++ (if c.kind = 3 then [35] else
              [31, 32] ++ (if c.kind = 8 then [35] else [33, 34])))))) ++
    [36, 37, 38]

def eventAt (c : Call) (site : Fin 39) : Observation :=
  let pc := sitePC c.base site
  ⟨pc, granulesAt pc (siteAt site).encoding,
    match site.val with
    | 0 => some (false, c.input + 8, 8)
    | 3 => some (false, c.input, 8)
    | 4 => some (false, c.state + 1504, 8)
    | 6 => some (false, c.queue, 8)
    | 8 => some (false, c.queue + 16, 8)
    | 17 => some (false, c.input + 24, 8)
    | 23 => some (false, c.state + 1336, 8)
    | 36 => some (true, c.output, 8)
    | _ => none⟩

def callTrace (c : Call) : List Observation := (callSites c).map (eventAt c)

end Libp2p.EventRoom.RISCV64
