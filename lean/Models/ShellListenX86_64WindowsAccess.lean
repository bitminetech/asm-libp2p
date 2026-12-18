import Requirements.ShellSockaddrX86_64Equal
import Models.ShellListenX86_64WindowsNative
namespace Libp2p.ShellListen.X86_64.Windows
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

structure EncodeGrant (layout : Layout) (base : Val) (s : Cpu) : Prop where
  loaded : ShellSockaddr.X86_64.ImageLoaded layout base s.mem
  code : ShellSockaddr.X86_64.EntrySpan base (ShellSockaddr.X86_64.image layout).length
  input : ShellSockaddr.X86_64.EntrySpan s.regs.rdi 32
  native : ShellSockaddr.X86_64.EntrySpan s.regs.rsi 32
  length : ShellSockaddr.X86_64.EntrySpan s.regs.rdx 8
  stack : ShellSockaddr.X86_64.EntrySpan s.regs.rsp 8
  inputAligned : s.regs.rdi.toNat % 8 = 0
  nativeAligned : s.regs.rsi.toNat % 8 = 0
  lengthAligned : s.regs.rdx.toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackPop : s.regs.rsp.toNat + 8 < 2^64
  owned : ∀ a, ShellSockaddr.X86_64.Output s a → ¬ ShellSockaddr.X86_64.ReadOnly layout base s a
  disjoint : ∀ a, ShellRoom.InBytes a s.regs.rsi 32 → ¬ ShellRoom.InBytes a s.regs.rdx 8
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ off ∈ ShellSockaddr.X86_64.offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off

def reachableMemory (s : Cpu) (q : Request) (m : Mem) :=
  (∀ x, ¬owned s q x → m.read x = s.mem.read x)

/-- Permissions, separation and code mapping at the nested address converter.
    The mapping is stable under any modification of caller-owned memory. -/
structure Linked (r : Rights) (b : Word) (s : Cpu) (q : Request) : Prop where
  target : canonical (addressPC b) = true
  read : ∀ j n, j+n ≤ 132 → r.read (desc s+word j) n
  execute : ∀ j < (ShellAddress.X86_64.image .windows).length, r.execute (addressPC b+word j) 1
  inputRead : ∀ j n, j+n ≤ 32 → r.read (input s+word j) n
  outputWrite : ∀ j n, j+n ≤ 32 → r.write (result s+8+word j) n
  nativeWrite : ∀ j n, j+n ≤ 32 → r.write (desc s+word j) n
  encodeCode : ∀ j < (ShellSockaddr.X86_64.image .windows).length, r.execute (sockaddrPC b+word j) 1
  mapped : ∀ u : Cpu, reachableMemory s q u.mem →
    u.regs.rdi = desc s → u.regs.rsi = desc s + 128 →
    u.regs.rdx = result s + 8 →
    u.regs.rsp = link s → ret u = addressRet b →
    ShellAddress.X86_64.nativeExtent u ≤ 128 → AccessGrant .windows (addressPC b) u
  encode : ∀ u : Cpu, reachableMemory s q u.mem →
    u.regs.rdi = input s → u.regs.rsi = desc s →
    u.regs.rdx = desc s + 128 →
    u.regs.rsp = link s → ret u = sockaddrRet b →
    EncodeGrant .windows (sockaddrPC b) u

end Libp2p.ShellListen.X86_64.Windows
