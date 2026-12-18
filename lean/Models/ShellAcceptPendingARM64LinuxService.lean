import Models.ShellAcceptPendingARM64LinuxAccess
namespace Libp2p.ShellAcceptPending.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


def dest (s : State) (q : Request) := events s+word q.cursor

def Temporary (s : State) (q : Request) (x : Word) :=
  (stack s x ∧ ¬∃ j : Nat, 0 ≤ j ∧ j+8 ≤ 64 ∧ Contains (frame s+word j) 8 x) ∨ extra s q x

def Unpublished (s : State) (q : Request) (m : Memory) :=
  ∀ x, ¬stack s x → ¬extra s q x → m.cells x = s.mem.cells x

def ReadyArgs (s : State) (q : Request) (u : State) :=
  u.readReg64 .x0 = q.listener ∧
  u.readReg64 .x1 = desc s ∧ u.readReg64 (.gpr 2) = desc s + 128

abbrev Next := Reply → State → Prop

def ServiceMap (_b : Word) (s : State) (_q : Request) :=
  ∀ j n, j+n ≤ 136 → s.mem.canWrite (desc s+word j) n = true

structure AcceptReply (s u v : State) : Prop where
  live : v.status = .Running
  resume : v.pc = u.pc+4
  stack : v.sp = u.sp
  keep : Kept u v
  limit : (v.readReg64 .x0).toNat < 2^63 → (sourceValue s v.mem).extent.toNat ≤ 128
  changes : ∀ x, ¬Contains (desc s) 132 x → v.mem.cells x = u.mem.cells x

  perms : ∀ x, v.mem.perm x = u.mem.perm x
  readable : ∀ x n, u.mem.canRead x n = true → v.mem.canRead x n = true
  writable : ∀ x n, v.mem.canWrite x n = u.mem.canWrite x n

def Opened (b : Word) (s : State) (q : Request) (u : State) (next : Next) :=
  ReadyArgs s q u ∧ Native b (acceptPC b) (acceptRet b) u ∧
    u.readReg64 (.gpr 3) = 526336 ∧ u.readReg64 (.gpr 8) = 242 ∧
    u.mem.read64 (desc s+128) = 128 ∧
    (∀ j n, j+n ≤ 136 → u.mem.canWrite (desc s+word j) n = true) ∧
    ∀ v, AcceptReply s u v → next ⟨v.readReg64 .x0,sourceValue s v.mem⟩ v

end Libp2p.ShellAcceptPending.ARM64.Linux
