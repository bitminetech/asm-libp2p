import Models.ShellAcceptPendingRISCV64Dispatch
import Requirements.ShellAddressRISCV64Equal
namespace Libp2p.ShellAcceptPending.RISCV64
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


def dest (state : Args) (q : Request) := state.events + word q.cursor
def source (state : Args) := state.frame+64
def lengthPtr (state : Args) := state.frame+192

def changes (p : Placement) (state : Args) (x : Word) :=
  InRange p state.frame 208 x ∨ InRange p state.events state.request.extent x ∨
    InRange p state.ctx state.extent x

def Permission (p : Placement) (start : Word) (n : Nat) :=
  ∀ j < n, p.writable (start+word j) ∧ p.ordinary (p.physical (start+word j))

structure Linked (p : Placement) (s : Machine) (base : Address) (state : Args) : Prop where
  returnX : p.executable (base+220)
  image : ShellAddress.RISCV64.ImageMapped (p.view s) (addressBase base)
  separate : ∀ x, changes p state x → ¬Code p (addressBase base) x
  localCode : ∀ i < executableExtent, ¬changes p state (p.physical (base+word i))
  scratch : Permission p (source state) 132
  access : ∀ q : Request, Valid q → q.extent = state.request.extent → 56 ≤ q.room →
    ∀ u, Stable p s u → nativeExtent p u (lengthPtr state) ≤ 128 →
      Grants p u (addressBase base) (source state) (dest state q+24) (lengthPtr state) (base+220)

structure Ready (p : Placement) (base : Address) (state : Args) (u : Machine) : Prop where
  pc : u.regs.get? .PC = some (base+148)
  descriptor : u.regs.get? .x10 = some state.request.listener
  address : u.regs.get? .x11 = some (source state)
  length : u.regs.get? .x12 = some (lengthPtr state)
  flags : u.regs.get? .x13 = some 526336#64
  number : u.regs.get? .x17 = some 242#64
  stack : u.regs.get? .x2 = some state.frame ∧ state.frame.toNat % 16 = 0
  capacity : readAt p u (lengthPtr state) = 128
  scratch : Permission p (source state) 132
  fetched : (fetch ()).run u = .ok (.F_Base 0x00000073) u
  decoded : (siteAt 37).encoding.decode.run u = .ok (.ECALL ()) u

structure Resumed (p : Placement) (u v : Machine) : Prop where
  stable : Stable p u v
  keep : ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → v.regs.get? r = u.regs.get? r

structure Resume (p : Placement) (base : Address) (state : Args)
    (d : Reply) (u v : Machine) : Prop extends Resumed p u v where
  memory : ∀ x, ¬InRange p (source state) 132 x → v.mem[x.toNat]? = u.mem[x.toNat]?
  result : v.regs.get? .x10 = some d.result
  peer : ¬failed d → ShellAddress.RISCV64.value p v (source state) (lengthPtr state) = d.peer ∧
    d.peer.extent.toNat ≤ 128
  pc : v.regs.get? .PC = some (base+152)

structure OptionReady (p : Placement) (base : Address) (state : Args) (fd : Word) (u : Machine) : Prop where
  pc : u.regs.get? .PC = some (base+184)
  socket : u.regs.get? .x10 = some fd
  level : u.regs.get? .x11 = some 6#64
  name : u.regs.get? .x12 = some 1#64
  address : u.regs.get? .x13 = some (state.frame+200)
  size : u.regs.get? .x14 = some 4#64
  number : u.regs.get? .x17 = some 208#64
  stack : u.regs.get? .x2 = some state.frame ∧ state.frame.toNat % 16 = 0
  enabled : readAt p u (state.frame+200) = 1
  fetched : (fetch ()).run u = .ok (.F_Base 0x00000073) u
  decoded : (siteAt 46).encoding.decode.run u = .ok (.ECALL ()) u

structure OptionReply (p : Placement) (base : Address) (u v : Machine) : Prop extends Resumed p u v where
  memory : v.mem = u.mem
  pc : v.regs.get? .PC = some (base+188)

end Libp2p.ShellAcceptPending.RISCV64
