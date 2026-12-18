import Requirements.ShellUdpSocketARM64MacOSEqual
import Models.ShellBindARM64MacOSAccess
namespace Libp2p.ShellUdpSocket.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

structure BindMapping (τ : Word) (b : Word) (s : State) : Prop where
  code : HasImage b s.mem
  codeExtent : b.toNat + 132 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 96 ≤ s.sp.toNat
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 30, s.readReg64 .lr ≠ b+word (4*i.val)
  placement : 464 ≤ b.toNat
  openCode : s.mem.canExec (openPC b) 4 = true
  openAlign : (openPC b).toNat % 4 = 0
  openExtent : (openPC b).toNat + 4 ≤ 2^64
  errorCode : s.mem.canExec (errorPC b) 4 = true
  errorAlign : (errorPC b).toNat % 4 = 0
  errorExtent : (errorPC b).toNat + 4 ≤ 2^64
  closeCode : s.mem.canExec (closePC b) 4 = true
  closeAlign : (closePC b).toNat % 4 = 0
  closeExtent : (closePC b).toNat + 4 ≤ 2^64
  setup : Setup.Grants b s
  setupFree : ∀ p, owned τ s p → ¬Contains (SetupPC b) 120 p ∧ ¬Contains (ShellPrepare.ARM64.api (SetupPC b)) 4 p
  aligned : (context s).toNat % 8 = 0
  extent : (context s).toNat + 48 ≤ 2^64
  independent : ∀ p, Contains (context s) 8 p → ¬body s p ∧ ¬work τ s p
  stackFree : ∀ p, body s p → ¬transient τ s p
  sources : ∀ x ∈ options s, ∀ p, Contains x 8 p → ¬owned τ s p
  errnoAlignment : τ.toNat % 4 = 0
  errnoExtent : τ.toNat + 4 ≤ 2^64
  errnoRead : s.mem.canRead τ 4 = true
  errnoFree : ∀ p, Contains τ 4 p → ¬Setup.owned s p
  childFree : ∀ p, owned τ s p → ¬Contains (ShellPrepare.ARM64.child (SetupPC b)) 60 p ∧
    ¬Contains (ShellFcntl.ARM64.api (ShellPrepare.ARM64.child (SetupPC b))) 4 p
  contextR : s.mem.canRead (context s) 8 = true
  contextW : s.mem.canWrite (context s) 8 = true
  stack : ∀ i, i+8 ≤ 32 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  separate : ∀ p, owned τ s p → ¬Contains b 120 p ∧ ¬Contains (s.readReg64 .lr) 4 p ∧
    ¬Contains (openPC b) 4 p ∧ ¬Contains (errorPC b) 4 p ∧ ¬Contains (closePC b) 4 p

def BindRun (τ : Word) (b : Word) (s : State) (post : Post) :=
    ∃ u, Single b s (launchTrace b s) u ∧ SocketReady b u (request .macos (family s)) ∧
    ∀ v err, Reply τ u v →
      if returned v = invalid then
        opened (returned v) err = Next.lookup none err ∧
        ∃ z, Single b v (rejectTrace b s) z ∧
          Recover τ b s post z none err ((launchTrace b s).length + 1 + (rejectTrace b s).length)
      else
        opened (returned v) err = .configure (returned v) ∧
        ∃ z, Single b v (admitTrace b s) z ∧
          Configure τ b s post z (returned v) ((launchTrace b s).length + 1 + (admitTrace b s).length)

end Libp2p.ShellUdpSocket.ARM64.MacOS

namespace Libp2p.ShellBind.ARM64.MacOS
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
    ShellUdpSocket.ARM64.MacOS.BindMapping q.errnoCell (openSocketPC b) u
  footprint : ∀ u : State, ReadyArgs s u → u.sp = frame s →
    ∀ x, ShellUdpSocket.ARM64.MacOS.owned q.errnoCell u x → Temporary s q x

def Opened (b : Word) (s : State) (q : Request) (u : State) (next : Next) :=
  ReadyArgs s u ∧ ShellUdpSocket.ARM64.MacOS.family u = family .macos q ∧
    ShellUdpSocket.ARM64.MacOS.Boundary q.errnoCell (openSocketPC b) u ∧
    ShellUdpSocket.ARM64.MacOS.BindRun q.errnoCell (openSocketPC b) u
      (fun τ base entry t ans _ =>
        τ = q.errnoCell → base = openSocketPC b → entry = u →
        ShellUdpSocket.ARM64.MacOS.Preserved u t ∧ ShellUdpSocket.ARM64.MacOS.Output u t ans ∧ next ans.result t)

end Libp2p.ShellBind.ARM64.MacOS
