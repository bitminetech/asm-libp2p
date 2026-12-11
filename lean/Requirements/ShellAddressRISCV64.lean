import Models.ShellAddressRISCV64
import Models.RISCV64Placement
import Models.ShellRoomRISCV64Call
import Proofs.ShellSockaddrRISCV64Memory

namespace Libp2p.ShellAddress.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchByte applyPeerWrites)
open Libp2p.ShellRoom.RISCV64 (Profile)
open ShellSockaddr (AddressValue)
open ShellSockaddr.RISCV64 (patchWidth WriteAt)

def volatile : Register → Bool
  | .PC | .nextPC | .x10 | .x5 | .x6 | .x7 | .x28 | .x29 | .x30 => true
  | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState

def Stable (p : Placement) (s t : Machine) : Prop := Kept s t ∧ RAMFrame p.ordinary s t

def value (p : Placement) (s : Machine) (input length : Address) : NativeValue :=
  ⟨mappedBytes (p.view s) length 4, mappedBytes (p.view s) input 2,
    mappedBytes (p.view s) (input + 2) 2, mappedBytes (p.view s) (input + 4) 4,
    mappedBytes (p.view s) (input + 8) 8, mappedBytes (p.view s) (input + 16) 8⟩

def nativeExtent (p : Placement) (s : Machine) (length : Address) : Nat :=
  (mappedBytes (p.view s) length 4).toNat

def encode (p : Placement) (s : Machine) (output : Address) (a : AddressValue) : Machine :=
  patchWidth 8 (patchWidth 8 (patchWidth 8 (patchWidth 8 s (p.physical output) a.family)
    (p.physical (output + 8)) a.port) (p.physical (output + 16)) a.lowIP) (p.physical (output + 24)) a.highIP

def referenceState (p : Placement) (s : Machine) (input output length : Address) : Machine :=
  match reference .linux (value p s input length) with
  | some a => encode p s output a
  | none => s

def Code (p : Placement) (base a : Address) : Prop :=
  ∃ i < executableExtent, p.physical (base + BitVec.ofNat 64 i) = a
def Input (p : Placement) (s : Machine) (source length a : Address) : Prop :=
  (∃ i < nativeExtent p s length, p.physical (source + BitVec.ofNat 64 i) = a) ∨
  (∃ i < 4, p.physical (length + BitVec.ofNat 64 i) = a)
def Output (p : Placement) (output a : Address) : Prop :=
  ∃ i < 32, p.physical (output + BitVec.ofNat 64 i) = a
def ReturnBytes (p : Placement) (stop a : Address) : Prop :=
  ∃ i < 2, p.physical (stop + BitVec.ofNat 64 i) = a

structure Boundary (p : Placement) (initial : Machine) (base input output length stop : Address) : Prop where
  codeValid : (⟨base, executableExtent⟩ : Region).Valid
  inputValid : (⟨input, nativeExtent p initial length⟩ : Region).Valid
  outputValid : (⟨output, 32⟩ : Region).Valid
  lengthValid : (⟨length, 4⟩ : Region).Valid
  even : base.toNat % 2 = 0
  returnEven : Sail.BitVec.access stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop
  argInput : initial.regs.get? .x10 = some input
  argOutput : initial.regs.get? .x12 = some output
  argLength : initial.regs.get? .x11 = some length
  link : initial.regs.get? .x1 = some stop
  atEntry : initial.regs.get? .PC = some base
  stack : ∃ sp : Address, initial.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  profile : ∀ t, Stable p initial t → Profile t
  fetch : ∀ t, Stable p initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, executableExtent⟩ a n → ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p initial t → ∀ off n, (n = 2 ∨ n = 4 ∨ n = 8) → off + n ≤ nativeExtent p initial length → off % n = 0 →
    ReadAt (p.view t) t (input + BitVec.ofNat 64 off) (p.physical (input + BitVec.ofNat 64 off)) n (.Load .Data)
  readUnmasked : ∀ t, Stable p initial t → ∀ a, Span ⟨input, nativeExtent p initial length⟩ a 1 →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  readLength : ∀ t, Stable p initial t → ReadAt (p.view t) t length (p.physical length) 4 (.Load .Data)
  lengthUnmasked : ∀ t, Stable p initial t →
    (transform_effective_address (.Virtaddr length) (.Load .Data)).run t = .ok (.Virtaddr length) t
  dataProfile : ∀ t, Stable p initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  inputAligned : input.toNat % 8 = 0
  outputAligned : output.toNat % 8 = 0
  lengthAligned : length.toNat % 8 = 0
  write : ∀ t, Stable p initial t → ∀ off n, (n = 2 ∨ n = 4 ∨ n = 8) → off + n ≤ 32 → off % n = 0 →
    WriteAt t (output + BitVec.ofNat 64 off) (p.physical (output + BitVec.ofNat 64 off)) n
  contiguousOutput : ∀ off i, off + i < 32 →
    p.physical (output + BitVec.ofNat 64 off) + BitVec.ofNat 64 i =
      p.physical (output + BitVec.ofNat 64 (off + i))
  ordinaryOutput : ∀ a, Output p output a → p.ordinary a
  separate : ∀ a, Output p output a → ¬ (Code p base a ∨ Input p initial input length a ∨ ReturnBytes p stop a)

def PeerSafe (p : Placement) (initial : Machine) (base input output length stop a : Address) : Prop :=
  p.ordinary a ∧ ¬ (Code p base a ∨ Input p initial input length a ∨ Output p output a ∨ ReturnBytes p stop a)

def publicEvent (base input output length : Address) (site : Nat) : Observation :=
  let i := sites[site]?.getD (siteAt 0)
  let pc := base + BitVec.ofNat 64 i.offset
  ⟨pc, granulesAt pc i.encoding, match site with
    | 0 => some (length + 0, 4)
    | 5 | 18 => some (input + 0, 2)
    | 8 => some (input + 8, 8)
    | 9 => some (input + 16, 8)
    | 21 => some (input + 4, 4)
    | 26 => some (input + 2, 2)
    | 32 => some (output + 0, 8)
    | 33 => some (output + 8, 8)
    | 34 => some (output + 16, 8)
    | 35 => some (output + 24, 8)
    | _ => none⟩

def publicTrace (base input output length : Address) (kind : PathKind) : List Observation :=
  (path kind).map (publicEvent base input output length)

end Libp2p.ShellAddress.RISCV64
