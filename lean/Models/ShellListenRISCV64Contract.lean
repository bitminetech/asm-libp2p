import Models.MuxRstRISCV64RAM
import Models.ShellListenRISCV64
import Models.RISCV64Placement
import Models.ShellListenContract

namespace Libp2p.ShellListen.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


/-- Machine-local registers changed by ShellListen or instruction retirement. -/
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
def Args.extent (_q : Args) := 72
def Args.slot (q : Args) (j : Nat) := q.ctx + 40 + word (8*j)
def addressBase (base : Address) := base - 1296
def sockaddrBase (base : Address) := base - 1408
def Covers (c : Word) (n : Nat) (a : Word) := ∃ i, i+8 ≤ n ∧ a = c + word i

structure Slot (state : Args) (a : Address) : Prop where
  aligned : a.toNat % 8 = 0
  valid : Covers state.frame 208 a ∨ Covers state.ctx state.extent a ∨
    Covers state.result 40 a ∨ Covers state.input 32 a

def InRange (p : Placement) (start : Word) (n : Nat) (x : Address) :=
  ∃ j < n, x = p.physical (start+word j)

def owned (p : Placement) (state : Args) (x : Address) :=
  InRange p state.frame 208 x ∨ InRange p state.ctx state.extent x ∨
    InRange p state.result 40 x ∨ InRange p state.input 32 x

inductive Borrowed (state : Args) : Address → Nat → Prop
  | wordAt {a : Address} : Slot state a → Borrowed state a 8

def readAt (p : Placement) (s : Machine) (x : Word) := mappedBytes (p.view s) x 8
structure Boundary (placement : Placement) (initial : Machine)
    (base : Address) (state : Args) (stop : Address) : Prop where
  stateExtent : (⟨state.ctx, state.extent⟩ : Region).Valid
  stateAligned : state.ctx.toNat % 8 = 0
  valid : Valid state.request
  resultExtent : (⟨state.result, 40⟩ : Region).Valid
  resultAligned : state.result.toNat % 8 = 0
  inputExtent : (⟨state.input, 32⟩ : Region).Valid
  inputAligned : state.input.toNat % 8 = 0
  resultPointer : initial.regs.get? .x12 = some state.result
  inputPointer : initial.regs.get? .x11 = some state.input
  countRead : readAt placement initial (state.ctx+32) = word state.request.count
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
  resultSeparate : ∀ a, InRange placement state.result 40 a →
    ¬InRange placement state.ctx state.extent a ∧ ¬InRange placement state.frame 208 a
  resultDistinct : ∀ i < 40, ∀ j < 40,
    placement.physical (state.result+word i) = placement.physical (state.result+word j) → i = j
  inputSeparate : ∀ a, InRange placement state.input 32 a →
    ¬InRange placement state.ctx state.extent a ∧ ¬InRange placement state.frame 208 a ∧
    ¬InRange placement state.result 40 a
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
def event (base : Address) (i : Fin 105) (data : Option (Address × Nat) := none) : Observation :=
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
   event base 15 (some ((state.result+32#64),8))]

def capacityTrace (base : Address) (state : Args) : List Observation :=
  [event base 16 (some ((state.ctx+32#64),8)),
   event base 17,
   event base 18,
   event base 19]

def familyTestTrace (base : Address) (state : Args) : List Observation :=
  [event base 20 (some (state.input,8)),
   event base 21,
   event base 22,
   event base 23]

def ipv6Trace (base : Address) : List Observation :=
  [event base 24]

def openSocketTrace (base : Address) : List Observation :=
  [event base 25,
   event base 26,
   event base 27,
   event base 28,
   event base 29]

def openedTrace (base : Address) : List Observation :=
  [event base 31]

def keepSocketTrace (base : Address) : List Observation :=
  [event base 32]

def listenOptTrace (base : Address) (state : Args) : List Observation :=
  [event base 33,
   event base 34,
   event base 35,
   event base 36,
   event base 37 (some ((state.frame+200#64),8)),
   event base 38,
   event base 39,
   event base 40]

def v6TestTrace (base : Address) : List Observation :=
  [event base 42,
   event base 43]

def v6Trace (base : Address) (state : Args) : List Observation :=
  [event base 44,
   event base 45,
   event base 46,
   event base 47,
   event base 48 (some ((state.frame+200#64),8)),
   event base 49,
   event base 50,
   event base 51]

def sockaddrTrace (base : Address) : List Observation :=
  [event base 53,
   event base 54,
   event base 55,
   event base 56]

def bindSocketTrace (base : Address) (state : Args) : List Observation :=
  [event base 57,
   event base 58,
   event base 59 (some ((state.frame+192#64),8)),
   event base 60]

def bindSocketTestTrace (base : Address) : List Observation :=
  [event base 62]

def listenSocketTrace (base : Address) : List Observation :=
  [event base 63,
   event base 64,
   event base 65]

def listenSocketTestTrace (base : Address) : List Observation :=
  [event base 67]

def localNameTrace (base : Address) (state : Args) : List Observation :=
  [event base 68,
   event base 69 (some ((state.frame+192#64),8)),
   event base 70,
   event base 71,
   event base 72,
   event base 73]

def localNameTestTrace (base : Address) : List Observation :=
  [event base 75]

def addressTrace (base : Address) : List Observation :=
  [event base 76,
   event base 77,
   event base 78,
   event base 79]

def installTrace (base : Address) (state : Args) : List Observation :=
  [event base 80 (some ((state.ctx+32#64),8)),
   event base 81,
   event base 82,
   event base 83,
   event base 84 (some ((state.slot state.request.count),8)),
   event base 85,
   event base 86 (some ((state.ctx+32#64),8)),
   event base 87]

def openFailedTrace (base : Address) : List Observation :=
  [event base 88,
   event base 89]

def closeSocketTrace (base : Address) : List Observation :=
  [event base 90,
   event base 91,
   event base 92]

def failureTrace (base : Address) (state : Args) : List Observation :=
  [event base 94 (some (state.result,8))]

def okTrace (base : Address) : List Observation :=
  [event base 95]

def leaveTrace (base : Address) (state : Args) : List Observation :=
  [event base 96 (some (state.frame,8)),
   event base 97 (some ((state.frame+8#64),8)),
   event base 98 (some ((state.frame+16#64),8)),
   event base 99 (some ((state.frame+24#64),8)),
   event base 100 (some ((state.frame+32#64),8)),
   event base 101 (some ((state.frame+40#64),8)),
   event base 102 (some ((state.frame+48#64),8)),
   event base 103,
   event base 104]

end Libp2p.ShellListen.RISCV64
