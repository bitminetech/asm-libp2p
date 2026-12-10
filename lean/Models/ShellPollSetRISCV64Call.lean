import Models.ShellPollSetRISCV64
import Models.RISCV64Placement
import Reference.ShellPollSet

namespace Libp2p.ShellPollSet.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def volatile : Register → Bool
  | .PC | .nextPC | .x10 | .x11 | .x12 | .x13 => true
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

def indexWord (p : Placement) (s : Machine) (input : Address) : Address :=
  mappedBytes (p.view s) input 8

def record (p : Placement) (s : Machine) (index array : Address) : Address :=
  baseAddress .posix array (indexWord p s index)

def socketWord (p : Placement) (s : Machine) (socket : Address) : BitVec 32 :=
  mappedBytes (p.view s) socket 4

def eventWord (p : Placement) (s : Machine) (events : Address) : BitVec 16 :=
  mappedBytes (p.view s) events 2

def packed (socket : BitVec 32) (events : BitVec 16) : BitVec 64 :=
  0#16 ++ events ++ socket

inductive Borrowed (socket events index : Address) : Address → Nat → Prop
  | indexWord : Borrowed socket events index index 8
  | socketField : Borrowed socket events index socket 4
  | eventsField : Borrowed socket events index events 2

/-- Virtual borrows, distinct physical bytes, and ordinary Linux RAM grants. -/
structure Boundary (p : Placement) (initial : Machine)
    (base socket events index array stop : Address) : Prop where
  codeValid : (⟨base, executableExtent⟩ : Region).Valid
  arrayBorrow : ArrayBorrow .posix array (indexWord p initial index)
    (fun a => p.ordinary (p.physical a)) (fun a => p.ordinary (p.physical a))
  inputsValid : ∀ a ∈ [socket, events, index], (⟨a, 8⟩ : Region).Valid
  even : base.toNat % 2 = 0
  returnEven : Sail.BitVec.access stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop
  inputsAligned : ∀ a ∈ [socket, events, index], a.toNat % 8 = 0
  profile : ∀ t, Stable p initial t → Profile t
  fetch : ∀ t, Stable p initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, executableExtent⟩ a n → ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p initial t → ∀ a n, Borrowed socket events index a n →
    ReadAt (p.view t) t a (p.physical a) n (.Load .Data)
  readUnmasked : ∀ t, Stable p initial t → ∀ a n, Borrowed socket events index a n →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p initial t →
    VarintLength.RISCV64.OrdinaryWordWrite t (record p initial index array)
      (p.physical (record p initial index array))
  contiguous : ∀ i < 8, p.physical (record p initial index array + BitVec.ofNat 64 i) =
    p.physical (record p initial index array) + BitVec.ofNat 64 i
  ordinaryOutput : ∀ i < 8, p.ordinary (p.physical (record p initial index array) + BitVec.ofNat 64 i)
  separateCode : ∀ i < executableExtent, ∀ j < 8,
    p.physical (base + BitVec.ofNat 64 i) ≠ p.physical (record p initial index array) + BitVec.ofNat 64 j
  separateInputs : ∀ a ∈ [socket, events, index], ∀ i < 8, ∀ j < 8,
    p.physical (a + BitVec.ofNat 64 i) ≠ p.physical (record p initial index array) + BitVec.ofNat 64 j

def executionPath : List (Fin 10) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

def publicEvent (base socket events index output : Address) (site : Fin 10) : Observation :=
  let slot := siteAt site
  let pc := sitePC base site
  ⟨pc, granulesAt pc slot.encoding,
    if site = 0 then some (index, 8)
    else if site = 3 then some (socket, 4)
    else if site = 4 then some (events, 2)
    else if site = 7 then some (output, 8) else none⟩

def publicTrace (base socket events index output : Address) : List Observation :=
  executionPath.map (publicEvent base socket events index output)

end Libp2p.ShellPollSet.RISCV64
