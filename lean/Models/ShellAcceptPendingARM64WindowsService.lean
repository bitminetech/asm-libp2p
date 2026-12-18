import Requirements.ShellAcceptOneARM64WindowsEqual
import Models.ShellAcceptPendingARM64WindowsAccess
namespace Libp2p.ShellAcceptOne.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

structure PendingMapping (b : Word) (s : State) : Prop where
  code : HasImage b s.mem
  codeExtent : b.toNat + 96 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 64 ≤ s.sp.toNat
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 24, s.readReg64 .lr ≠ b+word (4*i.val)
  placement : 224 ≤ b.toNat
  openCode : s.mem.canExec (openPC b) 12 = true
  openAlign : (openPC b).toNat % 4 = 0
  openExtent : (openPC b).toNat + 12 ≤ 2^64
  errorCode : s.mem.canExec (errorPC b) 12 = true
  errorAlign : (errorPC b).toNat % 4 = 0
  errorExtent : (errorPC b).toNat + 12 ≤ 2^64
  closeCode : s.mem.canExec (closePC b) 12 = true
  closeAlign : (closePC b).toNat % 4 = 0
  closeExtent : (closePC b).toNat + 12 ≤ 2^64
  setup : Setup.Grants b s
  setupFree : ∀ p, owned s p → ¬Contains (SetupPC b) 60 p ∧ ¬Contains (ShellNonblock.ARM64.api (SetupPC b)) 12 p
  aligned : (context s).toNat % 8 = 0
  extent : (context s).toNat + 8 ≤ 2^64
  independent : ∀ p, Contains (context s) 8 p → ¬body s p ∧ ¬work s p
  stackFree : ∀ p, body s p → ¬allowedWrites s p
  buffers : ∀ p, peerArea s p → ¬transient s p
  distinct : ∀ p, Contains (peerPtr s) 128 p → ¬Contains (lengthPtr s) 8 p
  addressLayout : (peerPtr s).toNat % 8 = 0 ∧ (peerPtr s).toNat + 128 ≤ 2^64
  lengthLayout : (lengthPtr s).toNat % 8 = 0 ∧ (lengthPtr s).toNat + 8 ≤ 2^64
  addressW : s.mem.canWrite (peerPtr s) 128 = true
  lengthR : s.mem.canRead (lengthPtr s) 4 = true
  lengthW : s.mem.canWrite (lengthPtr s) 4 = true
  contextR : s.mem.canRead (context s) 8 = true
  contextW : s.mem.canWrite (context s) 8 = true
  stack : ∀ i, i+8 ≤ 32 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  separate : ∀ p, owned s p → ¬Contains b 96 p ∧ ¬Contains (s.readReg64 .lr) 4 p ∧
    ¬Contains (openPC b) 12 p ∧ ¬Contains (errorPC b) 12 p ∧ ¬Contains (closePC b) 12 p

def PendingRun (b : Word) (s : State) (post : Memory → Post) :=
    ∃ u, Single b s (launchTrace b s) u ∧ SocketReady b u (request (listener s) (peerPtr s) (lengthPtr s)) ∧
    ∀ v err, AcceptReply s u v →
      if returned v = invalid then
        opened (returned v) err = Next.lookup none err ∧
        ∃ z, Single b v (rejectTrace b s) z ∧
          Recover b s (post v.mem) z none err ((launchTrace b s).length + 1 + (rejectTrace b s).length)
      else
        opened (returned v) err = .configure (returned v) ∧
        (returned v ≠ listener s ∧ v.mem.read64 (lengthPtr s) ≤ 128) ∧
        ∃ z, Single b v (admitTrace b s) z ∧
          Configure b s (post v.mem) z (returned v) ((launchTrace b s).length + 1 + (admitTrace b s).length)

end Libp2p.ShellAcceptOne.ARM64.Windows

namespace Libp2p.ShellAcceptPending.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


def dest (s : State) (q : Request) := events s+word q.cursor

def Temporary (s : State) (q : Request) (x : Word) :=
  (stack s x ∧ ¬∃ j : Nat, 0 ≤ j ∧ j+8 ≤ 64 ∧ Contains (frame s+word j) 8 x) ∨ extra s q x

def Unpublished (s : State) (q : Request) (m : Memory) :=
  ∀ x, ¬stack s x → ¬extra s q x → m.cells x = s.mem.cells x

def ReadyArgs (s : State) (_q : Request) (u : State) :=
  u.readReg64 .x0 = desc s + 136 ∧
  u.readReg64 .x1 = desc s ∧ u.readReg64 (.gpr 2) = desc s + 128

abbrev Next := Reply → State → Prop

structure ServiceMap (b : Word) (s : State) (q : Request) : Prop where
  grant : ∀ u : State, reachableMemory s q u.mem → ReadyArgs s q u →
    u.sp = frame s → u.readReg64 .lr = acceptRet b →
    ShellAcceptOne.ARM64.Windows.PendingMapping (acceptPC b) u
  footprint : ∀ u : State, ReadyArgs s q u → u.sp = frame s →
    ∀ x, ShellAcceptOne.ARM64.Windows.owned u x → Temporary s q x

def Opened (b : Word) (s : State) (q : Request) (u : State) (next : Next) :=
  ReadyArgs s q u ∧ ShellAcceptOne.ARM64.Windows.listener u = q.listener ∧
    ShellAcceptOne.ARM64.Windows.Boundary (acceptPC b) u ∧
    ShellAcceptOne.ARM64.Windows.PendingRun (acceptPC b) u
      (fun snap base entry t ans _ =>
        base = acceptPC b → entry = u →
        ShellAcceptOne.ARM64.Windows.Preserved u t ∧ ShellAcceptOne.ARM64.Windows.Output u t ans ∧
        ShellAcceptOne.ARM64.Windows.PeerEq u snap t.mem ∧
        ((ans.result.toNat < 2^63 → (sourceValue s snap).extent.toNat ≤ 128) →
          next ⟨ans.result,sourceValue s snap⟩ t))

end Libp2p.ShellAcceptPending.ARM64.Windows
