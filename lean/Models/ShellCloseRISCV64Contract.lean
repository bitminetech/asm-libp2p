import Models.MuxRstRISCV64RAM
import Models.ShellCloseRISCV64
import Models.RISCV64Placement
import Reference.ShellClose

namespace Libp2p.ShellClose.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


/-- Machine-local registers changed by ShellClose or instruction retirement. -/
def volatile : Register → Bool
  | .PC | .x1 | .x2 | .x5 | .nextPC | .x17 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 => true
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
  size : Address
  capacity : Nat
  stride : Address
  entries : Address

def Args.frame (q : Args) := q.sp - 64
def Covers (c : Word) (n : Nat) (a : Word) := ∃ i, i+8 ≤ n ∧ a = c + word i

structure Slot (state : Args) (a : Address) : Prop where
  aligned : a.toNat % 8 = 0
  valid : Covers state.frame 64 a ∨ Covers state.ctx state.size.toNat a

def InRange (p : Placement) (start : Word) (n : Nat) (x : Address) :=
  ∃ j < n, x = p.physical (start+word j)

def owned (p : Placement) (state : Args) (x : Address) :=
  InRange p state.frame 64 x ∨ InRange p state.ctx state.size.toNat x

inductive Borrowed (state : Args) : Address → Nat → Prop
  | wordAt {a : Address} : Slot state a → Borrowed state a 8

def readAt (p : Placement) (s : Machine) (x : Word) := mappedBytes (p.view s) x 8
def fixedSlots (p : Placement) (s : Machine) (q : Args) :=
  sockets (readAt p s) 0 24 (q.ctx+40)
def dynamicSlots (p : Placement) (s : Machine) (q : Args) :=
  sockets (readAt p s) q.stride q.capacity (q.ctx+q.entries)
def descriptors (p : Placement) (s : Machine) (q : Args) :=
  fixedSlots p s q ++ dynamicSlots p s q

structure Boundary (placement : Placement) (initial : Machine)
    (base : Address) (state : Args) (stop : Address) : Prop where
  stateExtent : (⟨state.ctx, state.size.toNat⟩ : Region).Valid
  stateAligned : state.ctx.toNat % 8 = 0
  header : 264 ≤ state.size.toNat
  count : 0 < state.capacity ∧ state.capacity ≤ 65536
  step : 32 ≤ state.stride.toNat ∧ state.stride.toNat % 8 = 0
  startOffset : 264 ≤ state.entries.toNat ∧ state.entries.toNat % 8 = 0
  span : state.entries.toNat + state.capacity * state.stride.toNat ≤ state.size.toNat
  unique : (released (descriptors placement initial state)).Nodup
  handles : ∀ fd ∈ released (descriptors placement initial state), fd.toNat < 2^31
  countRead : readAt placement initial (state.ctx+8) = word state.capacity
  strideRead : readAt placement initial (state.ctx+24) = state.stride
  entriesRead : readAt placement initial (state.ctx+88) = state.entries
  contextSize : mappedBytes (placement.view initial) state.ctx 8 = state.size
  code : (⟨base, executableExtent⟩ : Region).Valid
  image : ImageMapped (placement.view initial) base
  pc : initial.regs.get? .PC = some base
  statePointer : initial.regs.get? .x10 = some state.ctx
  stack : initial.regs.get? .x2 = some state.sp
  stackAligned : state.sp.toNat % 16 = 0
  reserve : 64 ≤ state.sp.toNat
  returnX : placement.executable stop
  stackSeparate : ∀ a, InRange placement state.frame 64 a → ¬InRange placement state.ctx state.size.toNat a
  stackDistinct : ∀ i < 64, ∀ j < 64, placement.physical (state.frame+word i) =
    placement.physical (state.frame+word j) → i = j
  distinct : ∀ i < state.size.toNat, ∀ j < state.size.toNat, placement.physical (state.ctx+word i) =
    placement.physical (state.ctx+word j) → i = j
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
def event (base : Address) (i : Fin 42) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

def enterTrace (base : Address) (state : Args) : List Observation :=
  [event base 0,
   event base 1 (some ((state.frame+56#64),8)),
   event base 2 (some ((state.frame+16#64),8)),
   event base 3 (some ((state.ctx+32#64),8)),
   event base 4 (some ((state.ctx+96#64),8)),
   event base 5,
   event base 6,
   event base 7]

def flatTrace (base a : Address) : List Observation :=
  [event base 8 (some (a,8)),
   event base 9,
   event base 10 (some (a,8)),
   event base 11,
   event base 12,
   event base 13,
   event base 14]

def gapTrace (base a : Address) : List Observation :=
  [event base 8 (some (a,8)),
   event base 9,
   event base 10 (some (a,8)),
   event base 11,
   event base 12,
   event base 13,
   event base 14,
   event base 15,
   event base 16]

def recordTrace (base a : Address) : List Observation :=
  [event base 8 (some (a,8)),
   event base 9,
   event base 10 (some (a,8)),
   event base 11,
   event base 17 (some ((a+16#64),8)),
   event base 18]

def checkTrace (base : Address) : List Observation :=
  [event base 19,
   event base 20]

def sendTrace (base : Address) (state : Args) : List Observation :=
  [event base 21 (some ((state.frame+24#64),8)),
   event base 22 (some ((state.frame+32#64),8)),
   event base 23 (some ((state.frame+40#64),8)),
   event base 24]

def reloadTrace (base : Address) (state : Args) : List Observation :=
  [event base 26 (some ((state.frame+24#64),8)),
   event base 27 (some ((state.frame+32#64),8)),
   event base 28 (some ((state.frame+40#64),8))]

def tickTrace (base : Address) : List Observation :=
  [event base 29,
   event base 30]

def switchTrace (base : Address) (state : Args) : List Observation :=
  [event base 31 (some ((state.frame+16#64),8)),
   event base 32,
   event base 33 (some ((state.ctx+88#64),8)),
   event base 34,
   event base 35 (some ((state.ctx+8#64),8)),
   event base 36 (some ((state.ctx+24#64),8)),
   event base 37]

def doneTrace (base : Address) (state : Args) : List Observation :=
  [event base 31 (some ((state.frame+16#64),8)),
   event base 32]

def leaveTrace (base : Address) (state : Args) : List Observation :=
  [event base 38,
   event base 39 (some ((state.frame+56#64),8)),
   event base 40,
   event base 41]

end Libp2p.ShellClose.RISCV64
