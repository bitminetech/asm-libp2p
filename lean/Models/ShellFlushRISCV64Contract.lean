import Models.MuxRstRISCV64RAM
import Models.ShellFlushRISCV64
import Models.RISCV64Placement
import Models.ShellFlushPlan

namespace Libp2p.ShellFlush.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


/-- Machine-local registers changed by ShellFlush or instruction retirement. -/
def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x7 | .x9 | .x10 | .x11 | .x12 | .x13
  | .x14 | .x15 | .x16 | .x17 | .x18 | .x19 | .x20 | .x21 | .x28 | .x29 | .x30 | .x31 => true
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
  events : Address
  used : Nat
  request : ShellConnEvent.Request
  lease : ShellDrop.Lease
  saved : Register → Address

def Args.frame (q : Args) := q.sp - 160
def Args.extent (q : Args) := 32 + q.used
def moveBase (base : Address) := base + 320
def eventBase (base : Address) := base - 192
def dropBase (base : Address) := base - 128
def Covers (c : Word) (n : Nat) (a : Word) := ∃ i, i+8 ≤ n ∧ a = c + word i

structure Slot (state : Args) (a : Address) : Prop where
  aligned : a.toNat % 8 = 0
  valid : Covers state.frame 160 a ∨ Covers state.ctx state.extent a ∨
    Covers state.events state.request.extent a

def InRange (p : Placement) (start : Word) (n : Nat) (x : Address) :=
  ∃ j < n, x = p.physical (start+word j)

def owned (p : Placement) (state : Args) (x : Address) :=
  InRange p state.frame 160 x ∨ InRange p state.ctx state.extent x ∨
    InRange p state.events state.request.extent x

inductive Borrowed (state : Args) : Address → Nat → Prop
  | wordAt {a : Address} : Slot state a → Borrowed state a 8

def readAt (p : Placement) (s : Machine) (x : Word) := mappedBytes (p.view s) x 8
structure Boundary (placement : Placement) (initial : Machine)
    (base : Address) (state : Args) (stop : Address) : Prop where
  stateExtent : (⟨state.ctx, state.extent⟩ : Region).Valid
  stateAligned : state.ctx.toNat % 8 = 0
  limit : state.used ≤ 1073741824
  valid : ShellConnEvent.Valid state.request
  eventExtent : (⟨state.events, state.request.extent⟩ : Region).Valid
  eventAligned : state.events.toNat % 8 = 0
  eligible : ShellDrop.Eligible state.lease
  fdBound : state.lease.socket.toNat < 2^31
  payload : ∀ i < state.used, placement.readable (state.ctx+32+word i) ∧
    placement.ordinary (placement.physical (state.ctx+32+word i))
  socketRead : readAt placement initial state.ctx = state.lease.socket
  handleRead : readAt placement initial (state.ctx+8) = state.request.handle
  usedRead : readAt placement initial (state.ctx+24) = word state.used
  extentRead : readAt placement initial state.events = word state.request.extent
  offsetRead : readAt placement initial (state.events+8) = word state.request.offset
  countRead : readAt placement initial (state.events+16) = word state.request.count
  eventPointer : initial.regs.get? .x11 = some state.events
  save9 : initial.regs.get? .x9 = some (state.saved .x9)
  save18 : initial.regs.get? .x18 = some (state.saved .x18)
  save19 : initial.regs.get? .x19 = some (state.saved .x19)
  save20 : initial.regs.get? .x20 = some (state.saved .x20)
  save21 : initial.regs.get? .x21 = some (state.saved .x21)
  code : (⟨base, executableExtent⟩ : Region).Valid
  image : ImageMapped (placement.view initial) base
  pc : initial.regs.get? .PC = some base
  statePointer : initial.regs.get? .x10 = some state.ctx
  stack : initial.regs.get? .x2 = some state.sp
  stackAligned : state.sp.toNat % 16 = 0
  reserve : 160 ≤ state.sp.toNat
  returnX : placement.executable stop
  stackSeparate : ∀ a, InRange placement state.frame 160 a → ¬InRange placement state.ctx state.extent a
  stackDistinct : ∀ i < 160, ∀ j < 160, placement.physical (state.frame+word i) =
    placement.physical (state.frame+word j) → i = j
  distinct : ∀ i < state.extent, ∀ j < state.extent, placement.physical (state.ctx+word i) =
    placement.physical (state.ctx+word j) → i = j
  eventSeparate : ∀ a, InRange placement state.events state.request.extent a →
    ¬InRange placement state.ctx state.extent a ∧ ¬InRange placement state.frame 160 a
  eventDistinct : ∀ i < state.request.extent, ∀ j < state.request.extent,
    placement.physical (state.events+word i) = placement.physical (state.events+word j) → i = j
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
def event (base : Address) (i : Fin 79) (data : Option (Address × Nat) := none) : Observation :=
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
   event base 7,
   event base 8,
   event base 9 (some ((state.ctx+24#64),8)),
   event base 10]

def reserveTrace (base : Address) (state : Args) : List Observation :=
  [event base 11 (some (state.events,8)),
   event base 12 (some ((state.events+8#64),8)),
   event base 13 (some ((state.events+16#64),8)),
   event base 14,
   event base 15,
   event base 16,
   event base 17,
   event base 18]

def readyTrace (base : Address) : List Observation :=
  [event base 19,
   event base 20]

def sendTrace (base : Address) (state : Args) : List Observation :=
  [event base 21 (some (state.ctx,8)),
   event base 22,
   event base 23,
   event base 24,
   event base 25,
   event base 26,
   event base 27,
   event base 28,
   event base 29]

def replyTrace (base : Address) : List Observation :=
  [event base 31,
   event base 32]

def zeroTrace (base : Address) : List Observation :=
  [event base 33]

def testTrace (base : Address) : List Observation :=
  [event base 34]

def creditTrace (base : Address) : List Observation :=
  [event base 35,
   event base 36]

def compactTrace (base : Address) (state : Args) : List Observation :=
  [event base 37,
   event base 38,
   event base 39,
   event base 40 (some ((state.frame+112),8)),
   event base 41 (some (((state.frame+112)+8#64),8)),
   event base 42 (some (((state.frame+112)+16#64),8)),
   event base 43 (some (((state.frame+112)+24#64),8)),
   event base 44 (some (((state.frame+112)+32#64),8)),
   event base 45,
   event base 46 (some (((state.frame+112)+40#64),8)),
   event base 47,
   event base 48,
   event base 49]

def recordTrace (base : Address) (state : Args) : List Observation :=
  [event base 50 (some ((state.ctx+24#64),8)),
   event base 51,
   event base 52,
   event base 53 (some ((state.ctx+8#64),8)),
   event base 54,
   event base 55 (some ((state.frame+112#64),8)),
   event base 56 (some ((state.frame+120#64),8)),
   event base 57 (some ((state.frame+128#64),8)),
   event base 58,
   event base 59]

def notifyTrace (base : Address) (state : Args) : List Observation :=
  [event base 51,
   event base 52,
   event base 53 (some ((state.ctx+8#64),8)),
   event base 54,
   event base 55 (some ((state.frame+112#64),8)),
   event base 56 (some ((state.frame+120#64),8)),
   event base 57 (some ((state.frame+128#64),8)),
   event base 58,
   event base 59]

def normalTrace (base : Address) : List Observation :=
  [event base 60]

def failedTrace (base : Address) : List Observation :=
  [event base 62,
   event base 63]

def dropTrace (base : Address) (state : Args) : List Observation :=
  [event base 64,
   event base 65,
   event base 66,
   event base 67 (some ((state.frame+112#64),8)),
   event base 68,
   event base 69]

def okTrace (base : Address) : List Observation :=
  [event base 70]

def leaveTrace (base : Address) (state : Args) : List Observation :=
  [event base 71 (some (state.frame,8)),
   event base 72 (some ((state.frame+8#64),8)),
   event base 73 (some ((state.frame+16#64),8)),
   event base 74 (some ((state.frame+24#64),8)),
   event base 75 (some ((state.frame+32#64),8)),
   event base 76 (some ((state.frame+40#64),8)),
   event base 77,
   event base 78]

end Libp2p.ShellFlush.RISCV64
