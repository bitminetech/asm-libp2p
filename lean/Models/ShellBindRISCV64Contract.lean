import Models.MuxRstRISCV64RAM
import Models.ShellBindRISCV64
import Models.RISCV64Placement
import Models.ShellBindContract

namespace Libp2p.ShellBind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


/-- Machine-local registers changed by ShellBind or instruction retirement. -/
def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x7 | .x9 | .x10 | .x11 | .x12 | .x13
  | .x14 | .x15 | .x16 | .x17 | .x18 | .x19 | .x20 | .x21 | .x22 | .x28 | .x29 | .x30 | .x31 => true
  | _ => false

structure Stable (placement : Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  memory : RAMFrame placement.ordinary s t

structure Args where
  ctx : Address
  sp : Address
  input : Address
  result : Address
  request : Request
  saved : Register → Address

def Args.frame (q : Args) := q.sp - 208
def Args.extent (_q : Args) := 136
def Args.slot (q : Args) (j : Nat) := q.ctx + 104 + word (8*j)
def addressBase (base : Address) := base - 1648
def sockaddrBase (base : Address) := base - 1760
def Covers (c : Word) (n : Nat) (a : Word) := ∃ i, i+8 ≤ n ∧ a = c + word i

structure Slot (state : Args) (a : Address) : Prop where
  aligned : a.toNat % 8 = 0
  valid : Covers state.frame 208 a ∨ Covers state.ctx state.extent a ∨
    Covers state.result 48 a ∨ Covers state.input 32 a

def InRange (p : Placement) (start : Word) (n : Nat) (x : Address) :=
  ∃ j < n, x = p.physical (start+word j)

def owned (p : Placement) (state : Args) (x : Address) :=
  InRange p state.frame 208 x ∨ InRange p state.ctx state.extent x ∨
    InRange p state.result 48 x ∨ InRange p state.input 32 x

inductive Borrowed (state : Args) : Address → Nat → Prop
  | wordAt {a : Address} : Slot state a → Borrowed state a 8

def readAt (p : Placement) (s : Machine) (x : Word) := mappedBytes (p.view s) x 8
structure Boundary (placement : Placement) (initial : Machine)
    (base : Address) (state : Args) (stop : Address) : Prop where
  stateExtent : (⟨state.ctx, state.extent⟩ : Region).Valid
  stateAligned : state.ctx.toNat % 8 = 0
  valid : Valid state.request
  resultExtent : (⟨state.result, 48⟩ : Region).Valid
  resultAligned : state.result.toNat % 8 = 0
  inputExtent : (⟨state.input, 32⟩ : Region).Valid
  inputAligned : state.input.toNat % 8 = 0
  resultPointer : initial.regs.get? .x12 = some state.result
  inputPointer : initial.regs.get? .x11 = some state.input
  countRead : readAt placement initial (state.ctx+96) = word state.request.count
  familyRead : readAt placement initial state.input = state.request.address.family
  portRead : readAt placement initial (state.input+8) = state.request.address.port
  lowRead : readAt placement initial (state.input+16) = state.request.address.lowIP
  highRead : readAt placement initial (state.input+24) = state.request.address.highIP
  save9 : initial.regs.get? .x9 = some (state.saved .x9)
  save18 : initial.regs.get? .x18 = some (state.saved .x18)
  save19 : initial.regs.get? .x19 = some (state.saved .x19)
  save20 : initial.regs.get? .x20 = some (state.saved .x20)
  save21 : initial.regs.get? .x21 = some (state.saved .x21)
  save22 : initial.regs.get? .x22 = some (state.saved .x22)
  code : (⟨base, executableExtent⟩ : Region).Valid
  image : ImageMapped (placement.view initial) base
  pc : initial.regs.get? .PC = some base
  statePointer : initial.regs.get? .x10 = some state.ctx
  stack : initial.regs.get? .x2 = some state.sp
  stackAligned : state.sp.toNat % 16 = 0
  reserve : 208 ≤ state.sp.toNat
  returnX : placement.executable stop
  stackSeparate : ∀ a, InRange placement state.frame 208 a → ¬InRange placement state.ctx state.extent a
  stackDistinct : ∀ i < 208, ∀ j < 208, placement.physical (state.frame+word i) =
    placement.physical (state.frame+word j) → i = j
  distinct : ∀ i < state.extent, ∀ j < state.extent, placement.physical (state.ctx+word i) =
    placement.physical (state.ctx+word j) → i = j
  resultSeparate : ∀ a, InRange placement state.result 48 a →
    ¬InRange placement state.ctx state.extent a ∧ ¬InRange placement state.frame 208 a
  resultDistinct : ∀ i < 48, ∀ j < 48,
    placement.physical (state.result+word i) = placement.physical (state.result+word j) → i = j
  inputSeparate : ∀ a, InRange placement state.input 32 a →
    ¬InRange placement state.ctx state.extent a ∧ ¬InRange placement state.frame 208 a ∧
    ¬InRange placement state.result 48 a
  returnPointer : initial.regs.get? .x1 = some stop
  even : base.toNat % 2 = 0
  returnEven : Sail.BitVec.access stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop
  profile : ∀ t, Stable placement initial t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetch : ∀ t, Stable placement initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Discv5.RISCV64.LinuxRAM.Span ⟨base, executableExtent⟩ a n →
      ReadAt (placement.view t) t a (placement.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable placement initial t → ∀ a n, Borrowed state a n →
    ReadAt (placement.view t) t a (placement.physical a) n (.Load .Data)
  readUnmasked : ∀ t, Stable placement initial t → ∀ a n, Borrowed state a n →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable placement initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ output, Slot state output → ∀ t, Stable placement initial t →
    VarintLength.RISCV64.OrdinaryWordWrite t output (placement.physical output)
  contiguous : ∀ output, Slot state output → ∀ i < 8,
    placement.physical (output + BitVec.ofNat 64 i) = placement.physical output + BitVec.ofNat 64 i
  ordinaryOutput : ∀ output, Slot state output → ∀ i < 8,
    placement.ordinary (placement.physical output + BitVec.ofNat 64 i)
  outputCodeApart : ∀ output, Slot state output → ∀ i < executableExtent, ∀ j < 8,
    placement.physical (base + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j
  outputReturnApart : ∀ output, Slot state output → ∀ i < 2, ∀ j < 8,
    placement.physical (stop + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j
def event (base : Address) (i : Fin 111) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

def enterTrace (base : Address) (state : Args) : List Observation :=
  [event base 0,
   event base 1 (some (state.frame,8)),
   event base 2 (some ((state.frame+8#64),8)),
   event base 3 (some ((state.frame+16#64),8)),
   event base 4 (some ((state.frame+24#64),8)),
   event base 5 (some ((state.frame+32#64),8)),
   event base 6 (some ((state.frame+40#64),8)),
   event base 7 (some ((state.frame+48#64),8)),
   event base 8,
   event base 9,
   event base 10]

def clearTrace (base : Address) (state : Args) : List Observation :=
  [event base 11 (some (state.result,8)),
   event base 12 (some ((state.result+8#64),8)),
   event base 13 (some ((state.result+16#64),8)),
   event base 14 (some ((state.result+24#64),8)),
   event base 15 (some ((state.result+32#64),8)),
   event base 16 (some ((state.result+40#64),8))]

def capacityTrace (base : Address) (state : Args) : List Observation :=
  [event base 17 (some ((state.ctx+96#64),8)),
   event base 18,
   event base 19,
   event base 20]

def familyTestTrace (base : Address) (state : Args) : List Observation :=
  [event base 21 (some (state.input,8)),
   event base 22,
   event base 23,
   event base 24]

def ipv6Trace (base : Address) : List Observation :=
  [event base 25]

def openSocketTrace (base : Address) : List Observation :=
  [event base 26,
   event base 27,
   event base 28,
   event base 29,
   event base 30]

def openedTrace (base : Address) : List Observation :=
  [event base 32]

def keepSocketTrace (base : Address) : List Observation :=
  [event base 33]

def v6TestTrace (base : Address) : List Observation :=
  [event base 34,
   event base 35]

def v6Trace (base : Address) (state : Args) : List Observation :=
  [event base 36,
   event base 37,
   event base 38,
   event base 39,
   event base 40 (some ((state.frame+200#64),8)),
   event base 41,
   event base 42,
   event base 43]

def recvBufTrace (base : Address) (state : Args) : List Observation :=
  [event base 45,
   event base 46,
   event base 47,
   event base 48,
   event base 49 (some ((state.frame+200#64),8)),
   event base 50,
   event base 51,
   event base 52]

def sendBufTrace (base : Address) (state : Args) : List Observation :=
  [event base 54,
   event base 55,
   event base 56,
   event base 57,
   event base 58 (some ((state.frame+200#64),8)),
   event base 59,
   event base 60,
   event base 61]

def sockaddrTrace (base : Address) : List Observation :=
  [event base 63,
   event base 64,
   event base 65,
   event base 66]

def bindSocketTrace (base : Address) (state : Args) : List Observation :=
  [event base 67,
   event base 68,
   event base 69 (some ((state.frame+192#64),8)),
   event base 70]

def bindSocketTestTrace (base : Address) : List Observation :=
  [event base 72]

def localNameTrace (base : Address) (state : Args) : List Observation :=
  [event base 73,
   event base 74 (some ((state.frame+192#64),8)),
   event base 75,
   event base 76,
   event base 77,
   event base 78]

def localNameTestTrace (base : Address) : List Observation :=
  [event base 80]

def addressTrace (base : Address) : List Observation :=
  [event base 81,
   event base 82,
   event base 83,
   event base 84]

def installTrace (base : Address) (state : Args) : List Observation :=
  [event base 85 (some ((state.ctx+96#64),8)),
   event base 86 (some ((state.result+8#64),8)),
   event base 87,
   event base 88,
   event base 89,
   event base 90 (some ((state.slot state.request.count),8)),
   event base 91,
   event base 92 (some ((state.ctx+96#64),8)),
   event base 93]

def openFailedTrace (base : Address) : List Observation :=
  [event base 94,
   event base 95]

def closeSocketTrace (base : Address) : List Observation :=
  [event base 96,
   event base 97,
   event base 98]

def failureTrace (base : Address) (state : Args) : List Observation :=
  [event base 100 (some (state.result,8))]

def okTrace (base : Address) : List Observation :=
  [event base 101]

def leaveTrace (base : Address) (state : Args) : List Observation :=
  [event base 102 (some (state.frame,8)),
   event base 103 (some ((state.frame+8#64),8)),
   event base 104 (some ((state.frame+16#64),8)),
   event base 105 (some ((state.frame+24#64),8)),
   event base 106 (some ((state.frame+32#64),8)),
   event base 107 (some ((state.frame+40#64),8)),
   event base 108 (some ((state.frame+48#64),8)),
   event base 109,
   event base 110]

end Libp2p.ShellBind.RISCV64
