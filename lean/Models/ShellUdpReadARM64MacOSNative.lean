import Models.ShellUdpReadARM64MacOSTrace
import Requirements.ShellAddressARM64Equal
namespace Libp2p.ShellUdpRead.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

structure Native (_b dest back : Word) (u : State) : Prop where
  pc : u.pc = dest
  live : u.status = .Running
  stack : u.sp.toNat % 16 = 0
  executable : u.mem.canExec u.pc 4 = true
  resume : u.readReg64 .lr = back

structure Ready (b : Word) (s : State) (q p : Request) (u : State) : Prop where
  native : Native b (api b) (resume b) u
  room : 2112 ≤ p.room
  writable : u.mem.canWrite (events s + word p.cursor + 64) 2048 = true
  capacity : u.mem.read64 (desc s+128) = 128
  scratch : ∀ i, i+8 ≤ 136 → u.mem.canWrite (desc s+word i) 8 = true
  socket : u.readReg64 .x0 = q.socket
  address : u.readReg64 .x1 = events s + word p.cursor + 64
  bytes : u.readReg64 (.gpr 2) = 2048
  flags : u.readReg64 (.gpr 3) = 128
  source : u.readReg64 (.gpr 4) = desc s
  length : u.readReg64 (.gpr 5) = desc s+128

def sourceValue (s : State) (m : Memory) : ShellAddress.NativeValue :=
  let d := desc s
  ⟨m.read32 (d+128),m.read16 d,m.read16 (d+2),m.read32 (d+4),m.read64 (d+8),m.read64 (d+16)⟩

def buffer (s : State) (p : Request) := events s + word p.cursor + 64

def Copied (s : State) (p : Request) (d : Reply) (n : Memory) :=
  ∀ j : Fin d.bytes.length, n.read8 (buffer s p + word j.val) = d.bytes[j]

def privateArea (τ : Word) (s : State) (x : Word) :=
  Contains (desc s) 132 x ∨ Contains τ 4 x

def result (x : Word) := x

structure Returned (τ : Word) (s : State) (p : Request) (d : Reply) (u v : State) : Prop where
  live : v.status = .Running
  resume : v.pc = u.readReg64 .lr
  stack : v.sp = u.sp
  keep : Kept u v
  count : match d.sender with
    | none => 2048 < (result (v.readReg64 .x0)).toNat
    | some source => result (v.readReg64 .x0) = word d.bytes.length ∧
        sourceValue s v.mem = source ∧ source.extent.toNat ≤ 128
  copied : Copied s p d v.mem
  perms : ∀ x, v.mem.perm x = u.mem.perm x
  readable : ∀ x n, u.mem.canRead x n = true → v.mem.canRead x n = true
  writable : ∀ x n, v.mem.canWrite x n = u.mem.canWrite x n
  changes : ∀ x, ¬privateArea τ s x → ¬Contains (buffer s p) d.bytes.length x →
    v.mem.cells x = u.mem.cells x

end Libp2p.ShellUdpRead.ARM64.MacOS
