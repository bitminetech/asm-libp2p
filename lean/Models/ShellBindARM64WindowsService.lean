import Requirements.ShellUdpSocketARM64WindowsEqual
import Models.ShellBindARM64WindowsAccess
namespace Libp2p.ShellUdpSocket.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

structure BindMapping (b : Word) (s : State) : Prop where
  code : HasImage b s.mem
  codeExtent : b.toNat + 116 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 64 ≤ s.sp.toNat
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 29, s.readReg64 .lr ≠ b+word (4*i.val)
  placement : 544 ≤ b.toNat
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
  reset : Reset.Grants b s
  resetFree : ∀ p, owned s p → ¬Contains (ResetPC b) 80 p ∧ ¬Contains (ShellNoConnreset.ARM64.api (ResetPC b)) 12 p
  aligned : (context s).toNat % 8 = 0
  extent : (context s).toNat + 8 ≤ 2^64
  independent : ∀ p, Contains (context s) 8 p → ¬body s p ∧ ¬work s p
  stackFree : ∀ p, body s p → ¬transient s p
  contextR : s.mem.canRead (context s) 8 = true
  contextW : s.mem.canWrite (context s) 8 = true
  stack : ∀ i, i+8 ≤ 32 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  separate : ∀ p, owned s p → ¬Contains b 116 p ∧ ¬Contains (s.readReg64 .lr) 4 p ∧
    ¬Contains (openPC b) 12 p ∧ ¬Contains (errorPC b) 12 p ∧ ¬Contains (closePC b) 12 p

def BindRun (b : Word) (s : State) (post : Post) :=
    ∃ u, Single b s (launchTrace b s) u ∧ SocketReady b u (request .windows (family s)) ∧
    ∀ v err, Reply u v →
      if returned v = invalid then
        opened (returned v) err = Next.lookup none err ∧
        ∃ z, Single b v (rejectTrace b s) z ∧
          Recover b s post z none err ((launchTrace b s).length + 1 + (rejectTrace b s).length)
      else
        opened (returned v) err = .configure (returned v) ∧
        ∃ z, Single b v (admitTrace b s) z ∧
          Configure b s post z (returned v) ((launchTrace b s).length + 1 + (admitTrace b s).length)

end Libp2p.ShellUdpSocket.ARM64.Windows

namespace Libp2p.ShellBind.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


def Temporary (s : State) (q : Request) (x : Word) :=
  (stack s x ∧ ¬∃ j : Nat, 0 ≤ j ∧ j+8 ≤ 64 ∧ Contains (frame s+word j) 8 x) ∨ extra s q x

def ReadyArgs (s : State) (u : State) :=
  u.readReg64 .x0 = frame s + 96

abbrev Next := Word → State → Prop

structure ServiceMap (b : Word) (s : State) (q : Request) : Prop where
  grant : ∀ u : State, reachableMemory s q u.mem → ReadyArgs s u →
    u.sp = frame s → u.readReg64 .lr = openSocketRet b →
    ShellUdpSocket.ARM64.Windows.BindMapping (openSocketPC b) u
  footprint : ∀ u : State, ReadyArgs s u → u.sp = frame s →
    ∀ x, ShellUdpSocket.ARM64.Windows.owned u x → Temporary s q x

def Opened (b : Word) (s : State) (q : Request) (u : State) (next : Next) :=
  ReadyArgs s u ∧ ShellUdpSocket.ARM64.Windows.family u = family .windows q ∧
    ShellUdpSocket.ARM64.Windows.Boundary (openSocketPC b) u ∧
    ShellUdpSocket.ARM64.Windows.BindRun (openSocketPC b) u
      (fun base entry t ans _ =>
        base = openSocketPC b → entry = u →
        ShellUdpSocket.ARM64.Windows.Preserved u t ∧ ShellUdpSocket.ARM64.Windows.Output u t ans ∧ next ans.result t)

end Libp2p.ShellBind.ARM64.Windows
