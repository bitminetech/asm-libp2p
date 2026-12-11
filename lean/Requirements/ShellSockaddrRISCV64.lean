import Models.ShellSockaddrRISCV64
import Models.RISCV64Placement
import Models.ShellRoomRISCV64Call
import Proofs.VarintLengthRISCV64Concurrency

namespace Libp2p.ShellSockaddr.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchByte applyPeerWrites)
open Libp2p.ShellRoom.RISCV64 (Stable Profile)

def patchWidth (n : Nat) (s : Machine) (physical : Address) (value : BitVec (8 * n)) : Machine :=
  (List.range n).foldl
    (fun m i => patchByte m (physical + BitVec.ofNat 64 i) ((value >>> (8 * i)).setWidth 8)) s

structure WriteAt (s : Machine) (address physical : Address) (width : Nat) : Prop where
  trans : (translateAddr (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Ok (.Physaddr physical, .PBMT_PMA, ())) s
  permit : (mem_write_ea (.Physaddr physical) width (.Store .Data) .PBMT_PMA false false false).run s = .ok (.Ok ()) s
  data : ∀ v : BitVec (8 * width),
    (mem_write_value (.Physaddr physical) width v (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok true) (patchWidth width s physical v)
  unmasked : (transform_effective_address (.Virtaddr address) (.Store .Data)).run s = .ok (.Virtaddr address) s

def addressValue (p : Placement) (s : Machine) (input : Address) : AddressValue :=
  ⟨mappedBytes (p.view s) input 8, mappedBytes (p.view s) (input + 8) 8,
    mappedBytes (p.view s) (input + 16) 8, mappedBytes (p.view s) (input + 24) 8⟩

def isIPv6 (p : Placement) (s : Machine) (input : Address) : Bool := (addressValue p s input).family == 6

def clearNative (p : Placement) (s : Machine) (output : Address) : Machine :=
  patchWidth 8 (patchWidth 8 (patchWidth 8 (patchWidth 8 s (p.physical output) 0)
    (p.physical (output + 8)) 0) (p.physical (output + 16)) 0) (p.physical (output + 24)) 0

def referenceState (p : Placement) (s : Machine) (input output length : Address) : Machine :=
  let a := addressValue p s input
  let v6 := isIPv6 p s input
  let fields := patchWidth 2 (patchWidth 2 (clearNative p s output) (p.physical output) (familyPrefix .linux v6))
    (p.physical (output + 2)) (networkPort a.port)
  let native := if v6 then patchWidth 8 (patchWidth 8 fields (p.physical (output + 8)) a.lowIP)
      (p.physical (output + 16)) a.highIP
    else patchWidth 4 fields (p.physical (output + 4)) (a.lowIP.setWidth 32)
  patchWidth 8 native (p.physical length) (resultLength a)

def Code (p : Placement) (base a : Address) : Prop :=
  ∃ i < executableExtent, p.physical (base + BitVec.ofNat 64 i) = a
def Input (p : Placement) (source a : Address) : Prop :=
  ∃ i < 32, p.physical (source + BitVec.ofNat 64 i) = a
def Output (p : Placement) (native length a : Address) : Prop :=
  (∃ i < 32, p.physical (native + BitVec.ofNat 64 i) = a) ∨
  (∃ i < 8, p.physical (length + BitVec.ofNat 64 i) = a)
def ReturnBytes (p : Placement) (stop a : Address) : Prop :=
  ∃ i < 2, p.physical (stop + BitVec.ofNat 64 i) = a

structure Boundary (p : Placement) (initial : Machine) (base input output length stop : Address) : Prop where
  codeValid : (⟨base, executableExtent⟩ : Region).Valid
  inputValid : (⟨input, 32⟩ : Region).Valid
  outputValid : (⟨output, 32⟩ : Region).Valid
  lengthValid : (⟨length, 8⟩ : Region).Valid
  even : base.toNat % 2 = 0
  returnEven : Sail.BitVec.access stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop
  argInput : initial.regs.get? .x10 = some input
  argOutput : initial.regs.get? .x11 = some output
  argLength : initial.regs.get? .x12 = some length
  link : initial.regs.get? .x1 = some stop
  atEntry : initial.regs.get? .PC = some base
  stack : ∃ sp : Address, initial.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  profile : ∀ t, Stable p initial t → Profile t
  fetch : ∀ t, Stable p initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, executableExtent⟩ a n → ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p initial t → ∀ off n, (n = 4 ∨ n = 8) → off + n ≤ 32 → off % n = 0 →
    ReadAt (p.view t) t (input + BitVec.ofNat 64 off) (p.physical (input + BitVec.ofNat 64 off)) n (.Load .Data)
  readUnmasked : ∀ t, Stable p initial t → ∀ a, Span ⟨input, 32⟩ a 1 →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  inputAligned : input.toNat % 8 = 0
  outputAligned : output.toNat % 8 = 0
  lengthAligned : length.toNat % 8 = 0
  write : ∀ t, Stable p initial t → ∀ off n, (n = 2 ∨ n = 4 ∨ n = 8) → off + n ≤ 32 → off % n = 0 →
    WriteAt t (output + BitVec.ofNat 64 off) (p.physical (output + BitVec.ofNat 64 off)) n
  writeLength : ∀ t, Stable p initial t → WriteAt t length (p.physical length) 8
  contiguousOutput : ∀ off i, off + i < 32 →
    p.physical (output + BitVec.ofNat 64 off) + BitVec.ofNat 64 i =
      p.physical (output + BitVec.ofNat 64 (off + i))
  contiguousLength : ∀ i < 8, p.physical length + BitVec.ofNat 64 i = p.physical (length + BitVec.ofNat 64 i)
  ordinaryOutput : ∀ a, Output p output length a → p.ordinary a
  separate : ∀ a, Output p output length a → ¬ (Code p base a ∨ Input p input a ∨ ReturnBytes p stop a)
  separateResults : ∀ i < 32, ∀ j < 8, p.physical (output + BitVec.ofNat 64 i) ≠ p.physical (length + BitVec.ofNat 64 j)

def PeerSafe (p : Placement) (base input output length stop a : Address) : Prop :=
  p.ordinary a ∧ ¬ (Code p base a ∨ Input p input a ∨ Output p output length a ∨ ReturnBytes p stop a)

def publicEvent (base input output length : Address) (site : Nat) : Observation :=
  let i := sites[site]?.getD (siteAt 0)
  let pc := base + BitVec.ofNat 64 i.offset
  ⟨pc, granulesAt pc i.encoding, match site with
    | 0 => some (input + 0, 8)
    | 1 => some (input + 8, 8)
    | 7 => some (output + 0, 8)
    | 8 | 27 => some (output + 8, 8)
    | 9 | 28 => some (output + 16, 8)
    | 10 => some (output + 24, 8)
    | 14 | 23 => some (output + 0, 2)
    | 15 | 24 => some (output + 2, 2)
    | 16 => some (input + 16, 4)
    | 17 => some (output + 4, 4)
    | 19 | 30 => some (length + 0, 8)
    | 25 => some (input + 16, 8)
    | 26 => some (input + 24, 8)
    | _ => none⟩

def publicTrace (base input output length : Address) (v6 : Bool) : List Observation :=
  (path v6).map (publicEvent base input output length)

end Libp2p.ShellSockaddr.RISCV64
