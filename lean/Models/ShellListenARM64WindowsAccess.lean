import Requirements.ShellSockaddrARM64Equal
import Models.ShellListenARM64WindowsNative
namespace Libp2p.ShellListen.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


open ShellSockaddr (Layout AddressValue)
open ShellAddress.ARM64 (HasImage nativeExtent)
open ShellSockaddr.ARM64 (Addr Disjoint)
structure AccessGrant (layout : Layout) (base : Addr) (s : State) : Prop where
  loaded : ShellAddress.ARM64.HasImage layout base s.mem
  codeExtent : base.toNat + 132 ≤ 2^64
  sourceRead : s.mem.canRead (s.readReg64 .x0) (nativeExtent s) = true
  extentRead : s.mem.canRead (s.readReg64 .x1) 4 = true
  outputWrite : s.mem.canWrite (s.readReg64 .x2) 32 = true
  sourceAligned : (s.readReg64 .x0).toNat % 8 = 0
  extentAligned : (s.readReg64 .x1).toNat % 8 = 0
  outputAligned : (s.readReg64 .x2).toNat % 8 = 0
  sourceExtent : (s.readReg64 .x0).toNat + nativeExtent s ≤ 2^64
  lengthExtent : (s.readReg64 .x1).toNat + 4 ≤ 2^64
  outputExtent : (s.readReg64 .x2).toNat + 32 ≤ 2^64
  outputSource : Disjoint (s.readReg64 .x2) 32 (s.readReg64 .x0) (nativeExtent s)
  outputLength : Disjoint (s.readReg64 .x2) 32 (s.readReg64 .x1) 4
  outputCode : Disjoint (s.readReg64 .x2) 32 base 132
  outputReturn : Disjoint (s.readReg64 .x2) 32 (s.readReg64 .lr) 4
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnOutside : ∀ i : Fin 33, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
  stackAligned : s.sp.toNat % 16 = 0

structure EncodeGrant (layout : Layout) (base : Addr) (s : State) : Prop where
  loaded : ShellSockaddr.ARM64.HasImage layout base s.mem
  codeExtent : base.toNat + 100 ≤ 2^64
  inputRead : s.mem.canRead (s.readReg64 .x0) 32 = true
  nativeWrite : s.mem.canWrite (s.readReg64 .x1) 32 = true
  lengthWrite : s.mem.canWrite (s.readReg64 .x2) 8 = true
  inputAligned : (s.readReg64 .x0).toNat % 8 = 0
  nativeAligned : (s.readReg64 .x1).toNat % 8 = 0
  lengthAligned : (s.readReg64 .x2).toNat % 8 = 0
  inputExtent : (s.readReg64 .x0).toNat + 32 ≤ 2^64
  nativeExtent : (s.readReg64 .x1).toNat + 32 ≤ 2^64
  lengthExtent : (s.readReg64 .x2).toNat + 8 ≤ 2^64
  nativeInput : Disjoint (s.readReg64 .x1) 32 (s.readReg64 .x0) 32
  lengthInput : Disjoint (s.readReg64 .x2) 8 (s.readReg64 .x0) 32
  nativeLength : Disjoint (s.readReg64 .x1) 32 (s.readReg64 .x2) 8
  nativeCode : Disjoint (s.readReg64 .x1) 32 base 100
  lengthCode : Disjoint (s.readReg64 .x2) 8 base 100
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  nativeReturn : Disjoint (s.readReg64 .x1) 32 (s.readReg64 .lr) 4
  lengthReturn : Disjoint (s.readReg64 .x2) 8 (s.readReg64 .lr) 4
  returnOutside : ∀ i : Fin 25, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
  stackAligned : s.sp.toNat % 16 = 0

def reachableMemory (s : State) (q : Request) (m : Memory) :=
  (∀ a, m.perm a = s.mem.perm a) ∧
  (∀ a k, s.mem.canRead a k = true → m.canRead a k = true) ∧
  (∀ a k, m.canWrite a k = s.mem.canWrite a k) ∧
  (∀ x, ¬owned s q x → m.cells x = s.mem.cells x)

/-- Permissions, separation and code mapping at the nested address converter.
    The mapping is stable under any modification of caller-owned memory. -/
structure Linked (b : Word) (s : State) (q : Request) : Prop where
  mapped : ∀ u : State, reachableMemory s q u.mem →
    u.readReg64 .x0 = desc s → u.readReg64 .x1 = desc s + 128 →
    u.readReg64 (.gpr 2) = result s + 8 →
    u.sp = frame s → u.readReg64 .lr = addressRet b →
    ShellAddress.ARM64.nativeExtent u ≤ 128 → AccessGrant .windows (addressPC b) u
  encode : ∀ u : State, reachableMemory s q u.mem →
    u.readReg64 .x0 = input s → u.readReg64 .x1 = desc s →
    u.readReg64 (.gpr 2) = desc s + 128 →
    u.sp = frame s → u.readReg64 .lr = sockaddrRet b →
    EncodeGrant .windows (sockaddrPC b) u

end Libp2p.ShellListen.ARM64.Windows
