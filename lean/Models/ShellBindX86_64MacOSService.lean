import Requirements.ShellUdpSocketX86_64MacOSEqual
import Models.ShellBindX86_64MacOSAccess
namespace Libp2p.ShellUdpSocket.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

structure BindMapping (r : Rights) (τ : Word) (b : Word) (s : Cpu) : Prop where
  codeImage : ImageLoaded b s.mem
  code : CodeRights r b
  targets : ∀ i ∈ offsets, canonical (b+word i) = true
  codeExtent : b.toNat + image.length + 15 ≤ 2^64
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackExtent : 64 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  retR : r.read s.regs.rsp 8
  placement : 448 ≤ b.toNat
  openCode : r.execute (openPC b) 5
  openTarget : canonical (openPC b) = true
  errorCode : r.execute (errorPC b) 5
  errorTarget : canonical (errorPC b) = true
  closeCode : r.execute (closePC b) 5
  closeTarget : canonical (closePC b) = true
  setup : Setup.Grants r b s
  setupFree : ∀ p, owned τ s p → ¬Region (SetupPC b) ShellPrepare.X86_64.image.length p ∧ ¬Region (ShellPrepare.X86_64.api (SetupPC b)) 5 p
  aligned : (context s).toNat % 8 = 0
  extent : (context s).toNat + 48 ≤ 2^64
  independent : ∀ p, Region (context s) 8 p → ¬body s p ∧ ¬work τ s p
  stackFree : ∀ p, body s p → ¬transient τ s p
  sources : ∀ x ∈ options s, ∀ p, Region x 8 p → ¬owned τ s p
  errnoAlignment : τ.toNat % 4 = 0
  errnoExtent : τ.toNat + 4 ≤ 2^64
  errnoRead : r.read τ 4
  errnoFree : ∀ p, Region τ 4 p → ¬Setup.owned s p
  childFree : ∀ p, owned τ s p → ¬Region (ShellPrepare.X86_64.child (SetupPC b)) ShellFcntl.X86_64.image.length p ∧
    ¬Region (ShellFcntl.X86_64.api (ShellPrepare.X86_64.child (SetupPC b))) 5 p
  contextR : r.read (context s) 8
  contextW : r.write (context s) 8
  stack : r.read (slot s) 8 ∧ r.write (slot s) 8
  push : r.read (outerLink s) 8 ∧ r.write (outerLink s) 8
  separate : ∀ p, owned τ s p → ¬Region b image.length p ∧ ¬Region s.regs.rsp 8 p ∧
    ¬Region (openPC b) 5 p ∧ ¬Region (errorPC b) 5 p ∧ ¬Region (closePC b) 5 p

def BindRun (r : Rights) (τ : Word) (b : Word) (s : Cpu) (post : Post) :=
    ∃ u, Single r b s (launchTrace b s) u ∧ SocketReady r b u (request .macos (family s)) ∧
    ∀ v err, Reply τ u v →
      if returned v = invalid then
        opened (returned v) err = Next.lookup none err ∧
        ∃ z, Single r b v (rejectTrace b s) z ∧
          Recover r τ b s post z none err ((launchTrace b s).length + 1 + (rejectTrace b s).length)
      else
        opened (returned v) err = .configure (returned v) ∧
        ∃ z, Single r b v (admitTrace b s) z ∧
          Configure r τ b s post z (returned v) ((launchTrace b s).length + 1 + (admitTrace b s).length)

end Libp2p.ShellUdpSocket.X86_64.MacOS

namespace Libp2p.ShellBind.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


def Temporary (s : Cpu) (q : Request) (x : Word) :=
  (stack s x ∧ ¬∃ j : Nat, 248 ≤ j ∧ j+8 ≤ 296 ∧ Region (frame s+word j) 8 x) ∨ extra s q x

def ReadyArgs (s : Cpu) (u : Cpu) :=
  u.regs.rdi = frame s + 48

abbrev Next := Word → Cpu → Prop

structure ServiceMap (r : Rights) (b : Word) (s : Cpu) (q : Request) : Prop where
  grant : ∀ u : Cpu, reachableMemory s q u.mem → ReadyArgs s u →
    u.regs.rsp = link s → ret u = openSocketRet b →
    ShellUdpSocket.X86_64.MacOS.BindMapping r q.errnoCell (openSocketPC b) u
  footprint : ∀ u : Cpu, ReadyArgs s u → u.regs.rsp = link s →
    ∀ x, ShellUdpSocket.X86_64.MacOS.owned q.errnoCell u x → Temporary s q x

def Opened (r : Rights) (b : Word) (s : Cpu) (q : Request) (u : Cpu) (next : Next) :=
  ReadyArgs s u ∧ ShellUdpSocket.X86_64.MacOS.family u = family .macos q ∧
    ShellUdpSocket.X86_64.MacOS.Boundary r q.errnoCell (openSocketPC b) u ∧
    ShellUdpSocket.X86_64.MacOS.BindRun r q.errnoCell (openSocketPC b) u
      (fun τ base entry t ans _ =>
        τ = q.errnoCell → base = openSocketPC b → entry = u →
        ShellUdpSocket.X86_64.MacOS.Preserved u t ∧ ShellUdpSocket.X86_64.MacOS.Output u t ans ∧ next ans.result t)

end Libp2p.ShellBind.X86_64.MacOS
