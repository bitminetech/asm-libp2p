import Requirements.ShellLayoutRISCV64Equal
import Models.MuxRstRISCV64RAM
import Models.ShellInitRISCV64
import Models.RISCV64Placement
import Reference.ShellInit

namespace Libp2p.ShellInit.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


/-- Machine-local registers changed by ShellInit, ShellLayout or instruction retirement. -/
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
  input : Address
  ctx : Address
  sp : Address
  size : Address

def Args.frame (q : Args) := q.sp - 64
def layoutBase (base : Address) := base - 160
def resume (base : Address) := base + 20

inductive Borrowed (state : Args) : Address → Nat → Prop
  | header : Borrowed state state.ctx 8
  | stack (j : Nat) (fit : j+8 ≤ 64) (aligned : j%8 = 0) :
    Borrowed state (state.frame+word j) 8

def Covers (c : Word) (n : Nat) (a : Word) := ∃ i, i+8 ≤ n ∧ a = c + word i

structure Slot (state : Args) (a : Address) : Prop where
  aligned : a.toNat % 8 = 0
  valid : Covers state.frame 64 a ∨ Covers state.ctx state.size.toNat a

def InRange (p : Placement) (start : Word) (n : Nat) (x : Address) :=
  ∃ j < n, x = p.physical (start+word j)

def owned (p : Placement) (state : Args) (x : Address) :=
  InRange p state.frame 64 x ∨ InRange p state.ctx state.size.toNat x

abbrev LBoundary := ShellLayout.RISCV64.Boundary

structure Boundary (placement : Placement) (initial : Machine)
    (base : Address) (state : Args) (stop : Address) : Prop where
  stateExtent : (⟨state.ctx, state.size.toNat⟩ : Region).Valid
  stateAligned : state.ctx.toNat % 8 = 0
  header : 8 ≤ state.size.toNat
  contextSize : mappedBytes (placement.view initial) state.ctx 8 = state.size
  code : (⟨base, executableExtent⟩ : Region).Valid
  image : ImageMapped (placement.view initial) base
  pc : initial.regs.get? .PC = some base
  paramPointer : initial.regs.get? .x10 = some state.input
  statePointer : initial.regs.get? .x11 = some state.ctx
  stack : initial.regs.get? .x2 = some state.sp
  stackAligned : state.sp.toNat % 16 = 0
  reserve : 64 ≤ state.sp.toNat
  inputExtent : (⟨state.input,16⟩ : Region).Valid
  leaf : ∀ t, Stable placement initial t → LBoundary placement t (layoutBase base) state.input state.frame (resume base)
  leafImage : ShellLayout.RISCV64.ImageMapped (placement.view initial) (layoutBase base)
  resumeX : placement.executable (resume base)
  returnX : placement.executable stop
  stackSeparate : ∀ a, InRange placement state.frame 64 a → ¬InRange placement state.ctx state.size.toNat a
  inputSeparate : ∀ a, owned placement state a → ¬InRange placement state.input 16 a
  leafSeparate : ∀ a, owned placement state a →
    ¬InRange placement (layoutBase base) ShellLayout.RISCV64.image.length a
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
   event base 2 (some ((state.frame+48#64),8)),
   event base 3,
   event base 4]

def rejectTrace (base : Address) : List Observation :=
  [event base 5]

def shortTrace (base : Address) (state : Args) : List Observation :=
  [event base 5,
   event base 6,
   event base 7 (some ((state.frame+48#64),8)),
   event base 8 (some (state.ctx,8)),
   event base 9 (some (state.frame,8)),
   event base 10]

def beginFillTrace (base : Address) (state : Args) : List Observation :=
  [event base 5,
   event base 6,
   event base 7 (some ((state.frame+48#64),8)),
   event base 8 (some (state.ctx,8)),
   event base 9 (some (state.frame,8)),
   event base 10,
   event base 11,
   event base 12,
   event base 13]

def slotTrace (base a : Address) : List Observation :=
  [event base 14 (some (a,8)),
   event base 15,
   event base 16,
   event base 17]

def fixedTrace (base : Address) (state : Args) : List Observation :=
  [event base 18 (some ((state.frame+8#64),8)),
   event base 19 (some ((state.frame+16#64),8)),
   event base 20 (some ((state.frame+24#64),8)),
   event base 21 (some ((state.frame+32#64),8)),
   event base 22 (some ((state.frame+40#64),8)),
   event base 23 (some ((state.ctx+8#64),8)),
   event base 24 (some ((state.ctx+16#64),8)),
   event base 25 (some ((state.ctx+24#64),8)),
   event base 26 (some ((state.ctx+32#64),8)),
   event base 27 (some ((state.ctx+80#64),8)),
   event base 28 (some ((state.ctx+88#64),8)),
   event base 29 (some ((state.ctx+96#64),8)),
   event base 30]

def recordTrace (base a : Address) : List Observation :=
  [event base 31 (some (a,8)),
   event base 32 (some ((a+16#64),8)),
   event base 33 (some ((a+24#64),8)),
   event base 34,
   event base 35,
   event base 36]

def readyTrace (base : Address) (state : Args) : List Observation :=
  [event base 37 (some ((state.ctx+72#64),8)),
   event base 38]

def leaveTrace (base : Address) (state : Args) : List Observation :=
  [event base 39 (some ((state.frame+56#64),8)),
   event base 40,
   event base 41]

end Libp2p.ShellInit.RISCV64
