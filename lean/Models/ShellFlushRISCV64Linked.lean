import Models.ShellFlushRISCV64Dispatch
import Requirements.ShellMoveRISCV64Equal
import Requirements.ShellDropRISCV64Equal
import Requirements.ShellConnEventRISCV64Equal

namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open ShellConnEvent

def descriptor (state : Args) := state.frame + 112
def payload (state : Args) := state.ctx + 32
def inputs (state : Args) : List Region :=
  [⟨descriptor state,48⟩,⟨descriptor state,0⟩,⟨payload state,state.used⟩]

def Separate (p : Placement) (state : Args) (base : Address) (len : Nat) :=
  ∀ i < len, ¬owned p state (p.physical (base+word i))

/-- Native execution profile and static mapping permissions for the two
    event calls. These do not constrain register values or buffer contents. -/
structure EventAccess (placement : Placement) (initial : Machine)
    (base state query stop : Address) (q : Request) : Prop where
  profile : ∀ t, ShellConnEvent.RISCV64.Stable placement initial t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetch : ∀ t, ShellConnEvent.RISCV64.Stable placement initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, ShellConnEvent.RISCV64.executableExtent⟩ a n →
      ReadAt (placement.view t) t a (placement.physical a) n (.InstructionFetch ())
  read : ∀ t, ShellConnEvent.RISCV64.Stable placement initial t → ∀ a n, ShellConnEvent.RISCV64.Borrowed state query a n →
    ReadAt (placement.view t) t a (placement.physical a) n (.Load .Data)
  readUnmasked : ∀ t, ShellConnEvent.RISCV64.Stable placement initial t → ∀ a n, ShellConnEvent.RISCV64.Borrowed state query a n →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, ShellConnEvent.RISCV64.Stable placement initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : Fits q → ∀ output, Target state q output → ∀ t, ShellConnEvent.RISCV64.Stable placement initial t →
    VarintLength.RISCV64.OrdinaryWordWrite t output (placement.physical output)
  contiguous : Fits q → ∀ output, Target state q output → ∀ i < 8,
    placement.physical (output + BitVec.ofNat 64 i) = placement.physical output + BitVec.ofNat 64 i
  ordinaryOutput : Fits q → ∀ output, Target state q output → ∀ i < 8,
    placement.ordinary (placement.physical output + BitVec.ofNat 64 i)
  outputCodeApart : Fits q → ∀ output, Target state q output → ∀ i < ShellConnEvent.RISCV64.executableExtent, ∀ j < 8,
    placement.physical (base + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j
  outputQueryApart : Fits q → ∀ output, Target state q output → ∀ i < 24, ∀ j < 8,
    placement.physical (query + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j
  outputReturnApart : Fits q → ∀ output, Target state q output → ∀ i < 2, ∀ j < 8,
    placement.physical (stop + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j

structure DropAccess (placement : Placement) (initial : Machine)
    (base state query err stop : Address) (q : Request) : Prop where
  profile : ∀ t, ShellDrop.RISCV64.Stable placement initial t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetch : ∀ t, ShellDrop.RISCV64.Stable placement initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, ShellDrop.RISCV64.executableExtent⟩ a n →
      ReadAt (placement.view t) t a (placement.physical a) n (.InstructionFetch ())
  read : ∀ t, ShellDrop.RISCV64.Stable placement initial t → ∀ a n, ShellDrop.RISCV64.Borrowed state query err a n →
    ReadAt (placement.view t) t a (placement.physical a) n (.Load .Data)
  readUnmasked : ∀ t, ShellDrop.RISCV64.Stable placement initial t → ∀ a n, ShellDrop.RISCV64.Borrowed state query err a n →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, ShellDrop.RISCV64.Stable placement initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : Fits q → ∀ output, ShellDrop.RISCV64.Slot state query q output → ∀ t, ShellDrop.RISCV64.Stable placement initial t →
    VarintLength.RISCV64.OrdinaryWordWrite t output (placement.physical output)
  contiguous : Fits q → ∀ output, ShellDrop.RISCV64.Slot state query q output → ∀ i < 8,
    placement.physical (output + BitVec.ofNat 64 i) = placement.physical output + BitVec.ofNat 64 i
  ordinaryOutput : Fits q → ∀ output, ShellDrop.RISCV64.Slot state query q output → ∀ i < 8,
    placement.ordinary (placement.physical output + BitVec.ofNat 64 i)
  outputCodeApart : Fits q → ∀ output, ShellDrop.RISCV64.Slot state query q output → ∀ i < ShellDrop.RISCV64.executableExtent, ∀ j < 8,
    placement.physical (base + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j
  outputErrorApart : Fits q → ∀ output, ShellDrop.RISCV64.Slot state query q output → ∀ i < 8, ∀ j < 8,
    placement.physical (err + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j
  outputReturnApart : Fits q → ∀ output, ShellDrop.RISCV64.Slot state query q output → ∀ i < 2, ∀ j < 8,
    placement.physical (stop + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j


/-- The loader supplies all three actual callees, with disjoint data and
    code. Permission grants persist when only the documented volatile
    registers and ordinary memory change. -/
structure Linked (p : Placement) (s : Machine) (base : Address) (state : Args) : Prop where
  addressable : state.ctx.toNat + state.extent < 2^64
  codeFree : Separate p state base image.length
  moveFree : Separate p state (moveBase base) Copy.RISCV64.image.length
  eventFree : Separate p state (eventBase base) ShellConnEvent.RISCV64.image.length
  dropFree : Separate p state (dropBase base) ShellDrop.RISCV64.image.length
  moveCode : Copy.RISCV64.InvocationCode p (moveBase base) s
  eventCode : ShellConnEvent.RISCV64.ImageMapped (p.view s) (eventBase base)
  dropCode : ShellDrop.RISCV64.ImageMapped (p.view s) (dropBase base)
  eventExtent : (⟨eventBase base,ShellConnEvent.RISCV64.executableExtent⟩ : Region).Valid
  dropExtent : (⟨dropBase base,ShellDrop.RISCV64.executableExtent⟩ : Region).Valid
  isolated : Copy.RISCV64.IsolatedWrites p ⟨payload state,state.used⟩
  moveAccess : ∀ t, Stable p s t →
    Copy.RISCV64.Boundary p t (moveBase base) (inputs state) ⟨payload state,state.used⟩
  eventAccess : ∀ t, Stable p s t → ∀ n, n ≤ state.used →
    EventAccess p t (eventBase base) state.events (descriptor state) (base+240)
      (sentEvent state.request n)
  dropAccess : ∀ t, Stable p s t → ∀ n e, n ≤ state.used →
    DropAccess p t (dropBase base) state.events state.ctx (descriptor state) (base+280)
      (closedEvent state.request n e)

end Libp2p.ShellFlush.RISCV64
