import Models.ShellUdpReadX86_64MacOSNative
namespace Libp2p.ShellUdpRead.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


open ShellSockaddr (Layout AddressValue)
open ShellAddress.X86_64 (ImageLoaded EntrySpan nativeExtent Output ReadOnly image offsets)
structure AccessGrant (layout : Layout) (base : Val) (s : Cpu) : Prop where
  loaded : ShellAddress.X86_64.ImageLoaded layout base s.mem
  code : EntrySpan base (ShellAddress.X86_64.image layout).length
  input : EntrySpan s.regs.rdi (nativeExtent s)
  length : EntrySpan s.regs.rsi 4
  output : EntrySpan s.regs.rdx 32
  stack : EntrySpan s.regs.rsp 8
  inputAligned : s.regs.rdi.toNat % 8 = 0
  lengthAligned : s.regs.rsi.toNat % 8 = 0
  outputAligned : s.regs.rdx.toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackPop : s.regs.rsp.toNat + 8 < 2^64
  owned : ∀ a, Output s a → ¬ ReadOnly layout base s a
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ off ∈ ShellAddress.X86_64.offsets layout, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off

def Partner (s : Cpu) (q : Request) (p : Request) :=
  Valid p ∧ p.extent = q.extent ∧ p.index = q.index ∧ p.socket = q.socket ∧ 2112 ≤ p.room ∧
    s.regs.rsp.toNat % 16 = 8

def reachableMemory (τ : Word) (s : Cpu) (q : Request) (m : Mem) :=
  (∀ x, ¬owned τ s q x → m.read x = s.mem.read x)

/-- Permissions, separation and code mapping at the nested address converter.
    The mapping is stable under any modification of caller-owned memory. -/
structure Linked (r : Rights) (τ : Word) (b : Word) (s : Cpu) (q : Request) : Prop where
  target : canonical (addressBase b) = true
  read : ∀ j n, j+n ≤ 132 → r.read (desc s+word j) n
  execute : ∀ j < (ShellAddress.X86_64.image .macos).length, r.execute (addressBase b+word j) 1
  mapped : ∀ p (u : Cpu), Partner s q p → reachableMemory τ s q u.mem →
    u.regs.rdi = desc s → u.regs.rsi = desc s + 128 →
    u.regs.rdx = events s + word p.cursor + 24 →
    u.regs.rsp = link s → ret u = b+146 →
    ShellAddress.X86_64.nativeExtent u ≤ 128 → AccessGrant .macos (addressBase b) u

end Libp2p.ShellUdpRead.X86_64.MacOS
