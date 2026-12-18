import Requirements.ShellSockaddrRISCV64Equal
import Models.ShellBindRISCV64Dispatch
import Requirements.ShellAddressRISCV64Equal
namespace Libp2p.ShellBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open ShellAddress.RISCV64 (Code Output Input nativeExtent ReturnBytes)
open ShellSockaddr.RISCV64 (WriteAt)
open ShellRoom.RISCV64 (Profile)

structure Grants (p : Placement) (initial : Machine) (base input output length stop : Address) : Prop where
  codeValid : (⟨base, ShellAddress.RISCV64.executableExtent⟩ : Region).Valid
  inputValid : (⟨input, nativeExtent p initial length⟩ : Region).Valid
  outputValid : (⟨output, 32⟩ : Region).Valid
  lengthValid : (⟨length, 4⟩ : Region).Valid
  even : base.toNat % 2 = 0
  returnEven : Sail.BitVec.access stop 0 = 0#1
  returnOutside : ∀ site ∈ ShellAddress.RISCV64.sites, base + BitVec.ofNat 64 site.offset ≠ stop
  profile : ∀ t, ShellAddress.RISCV64.Stable p initial t → Profile t
  fetch : ∀ t, ShellAddress.RISCV64.Stable p initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, ShellAddress.RISCV64.executableExtent⟩ a n → ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, ShellAddress.RISCV64.Stable p initial t → ∀ off n, (n = 2 ∨ n = 4 ∨ n = 8) → off + n ≤ nativeExtent p initial length → off % n = 0 →
    ReadAt (p.view t) t (input + BitVec.ofNat 64 off) (p.physical (input + BitVec.ofNat 64 off)) n (.Load .Data)
  readUnmasked : ∀ t, ShellAddress.RISCV64.Stable p initial t → ∀ a, Span ⟨input, nativeExtent p initial length⟩ a 1 →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  readLength : ∀ t, ShellAddress.RISCV64.Stable p initial t → ReadAt (p.view t) t length (p.physical length) 4 (.Load .Data)
  lengthUnmasked : ∀ t, ShellAddress.RISCV64.Stable p initial t →
    (transform_effective_address (.Virtaddr length) (.Load .Data)).run t = .ok (.Virtaddr length) t
  dataProfile : ∀ t, ShellAddress.RISCV64.Stable p initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  inputAligned : input.toNat % 8 = 0
  outputAligned : output.toNat % 8 = 0
  lengthAligned : length.toNat % 8 = 0
  write : ∀ t, ShellAddress.RISCV64.Stable p initial t → ∀ off n, (n = 2 ∨ n = 4 ∨ n = 8) → off + n ≤ 32 → off % n = 0 →
    WriteAt t (output + BitVec.ofNat 64 off) (p.physical (output + BitVec.ofNat 64 off)) n
  contiguousOutput : ∀ off i, off + i < 32 →
    p.physical (output + BitVec.ofNat 64 off) + BitVec.ofNat 64 i =
      p.physical (output + BitVec.ofNat 64 (off + i))
  ordinaryOutput : ∀ a, Output p output a → p.ordinary a
  separate : ∀ a, Output p output a → ¬ (Code p base a ∨ Input p initial input length a ∨ ReturnBytes p stop a)




structure EncodeGrants (p : Placement) (initial : Machine) (base input output length stop : Address) : Prop where
  codeValid : (⟨base, ShellSockaddr.RISCV64.executableExtent⟩ : Region).Valid
  inputValid : (⟨input, 32⟩ : Region).Valid
  outputValid : (⟨output, 32⟩ : Region).Valid
  lengthValid : (⟨length, 8⟩ : Region).Valid
  even : base.toNat % 2 = 0
  returnEven : Sail.BitVec.access stop 0 = 0#1
  returnOutside : ∀ site ∈ ShellSockaddr.RISCV64.sites, base + BitVec.ofNat 64 site.offset ≠ stop
  profile : ∀ t, ShellRoom.RISCV64.Stable p initial t → Profile t
  fetch : ∀ t, ShellRoom.RISCV64.Stable p initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, ShellSockaddr.RISCV64.executableExtent⟩ a n → ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, ShellRoom.RISCV64.Stable p initial t → ∀ off n, (n = 4 ∨ n = 8) → off + n ≤ 32 → off % n = 0 →
    ReadAt (p.view t) t (input + BitVec.ofNat 64 off) (p.physical (input + BitVec.ofNat 64 off)) n (.Load .Data)
  readUnmasked : ∀ t, ShellRoom.RISCV64.Stable p initial t → ∀ a, Span ⟨input, 32⟩ a 1 →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, ShellRoom.RISCV64.Stable p initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  inputAligned : input.toNat % 8 = 0
  outputAligned : output.toNat % 8 = 0
  lengthAligned : length.toNat % 8 = 0
  write : ∀ t, ShellRoom.RISCV64.Stable p initial t → ∀ off n, (n = 2 ∨ n = 4 ∨ n = 8) → off + n ≤ 32 → off % n = 0 →
    WriteAt t (output + BitVec.ofNat 64 off) (p.physical (output + BitVec.ofNat 64 off)) n
  writeLength : ∀ t, ShellRoom.RISCV64.Stable p initial t → WriteAt t length (p.physical length) 8
  contiguousOutput : ∀ off i, off + i < 32 →
    p.physical (output + BitVec.ofNat 64 off) + BitVec.ofNat 64 i =
      p.physical (output + BitVec.ofNat 64 (off + i))
  contiguousLength : ∀ i < 8, p.physical length + BitVec.ofNat 64 i = p.physical (length + BitVec.ofNat 64 i)
  ordinaryOutput : ∀ a, ShellSockaddr.RISCV64.Output p output length a → p.ordinary a
  separate : ∀ a, ShellSockaddr.RISCV64.Output p output length a → ¬ (ShellSockaddr.RISCV64.Code p base a ∨ ShellSockaddr.RISCV64.Input p input a ∨ ShellSockaddr.RISCV64.ReturnBytes p stop a)
  separateResults : ∀ i < 32, ∀ j < 8, p.physical (output + BitVec.ofNat 64 i) ≠ p.physical (length + BitVec.ofNat 64 j)


def source (state : Args) := state.frame+64
def lengthPtr (state : Args) := state.frame+192

def changes (p : Placement) (state : Args) (x : Word) :=
  InRange p state.frame 208 x ∨ InRange p state.result 48 x ∨ InRange p state.ctx state.extent x

def Permission (p : Placement) (start : Word) (n : Nat) :=
  ∀ j < n, p.writable (start+word j) ∧ p.ordinary (p.physical (start+word j))

structure Linked (p : Placement) (s : Machine) (base : Address) (state : Args) : Prop where
  returnX : p.executable (base+266)
  image : ShellAddress.RISCV64.ImageMapped (p.view s) (addressBase base)
  separate : ∀ x, changes p state x → ¬Code p (addressBase base) x
  encodeReturn : p.executable (base+194)
  encodeImage : ShellSockaddr.RISCV64.ImageMapped (p.view s) (sockaddrBase base)
  encodeSeparate : ∀ x, changes p state x → ¬ShellSockaddr.RISCV64.Code p (sockaddrBase base) x
  localCode : ∀ i < executableExtent, ¬changes p state (p.physical (base+word i))
  scratch : Permission p (source state) 132
  encode : ∀ u, Stable p s u →
    EncodeGrants p u (sockaddrBase base) state.input (source state) (lengthPtr state) (base+194)
  access : ∀ u, Stable p s u → nativeExtent p u (lengthPtr state) ≤ 128 →
    Grants p u (addressBase base) (source state) (state.result+16) (lengthPtr state) (base+266)

structure Ready (base : Address) (state : Args) (j : Fin 111) (u : Machine) : Prop where
  pc : u.regs.get? .PC = some (sitePC base j)
  stack : u.regs.get? .x2 = some state.frame ∧ state.frame.toNat % 16 = 0
  fetched : (fetch ()).run u = .ok (.F_Base 0x00000073) u
  decoded : (siteAt j).encoding.decode.run u = .ok (.ECALL ()) u

structure Reply (p : Placement) (base : Address) (state : Args) (j : Fin 111)
    (res : Word) (u v : Machine) : Prop where
  stable : Stable p u v
  keep : ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → v.regs.get? r = u.regs.get? r
  result : v.regs.get? .x10 = some res
  pc : v.regs.get? .PC = some (sequentialTarget base j)
  memory : ∀ x, (j.val = 79 → ¬InRange p (source state) 132 x) → v.mem[x.toNat]? = u.mem[x.toNat]?
  size : j.val = 79 → ¬res.toInt < 0 →
    (ShellAddress.RISCV64.value p v (source state) (lengthPtr state)).extent.toNat ≤ 128

def blank (p : Placement) (state : Args) (u : Machine) :=
  let put := VarintLength.RISCV64.patchWord
  let x := put u (p.physical state.result) 0
  let x := put x (p.physical (state.result+8)) 0
  let x := put x (p.physical (state.result+16)) 0
  let x := put x (p.physical (state.result+24)) 0
  let x := put x (p.physical (state.result+32)) 0
  put x (p.physical (state.result+40)) 0

def Cleared (p : Placement) (s : Machine) (state : Args) (t : Machine) :=
  ∃ orig : Machine, (∀ x, ¬InRange p state.frame 208 x → orig.mem[x.toNat]? = s.mem[x.toNat]?) ∧
    ∀ x, ¬InRange p state.frame 208 x → t.mem[x.toNat]? = (blank p state orig).mem[x.toNat]?

end Libp2p.ShellBind.RISCV64
