import Requirements.ShellUdpSocketX86_64WindowsEqual
import Models.ShellBindX86_64WindowsAccess
namespace Libp2p.ShellUdpSocket.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

structure BindMapping (r : Rights) (b : Word) (s : Cpu) : Prop where
  codeImage : ImageLoaded b s.mem
  code : CodeRights r b
  targets : ∀ i ∈ offsets, canonical (b+word i) = true
  codeExtent : b.toNat + image.length ≤ 2^64
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackExtent : 144 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  retR : r.read s.regs.rsp 8
  placement : 464 ≤ b.toNat
  openCode : r.execute (openPC b) 6
  openTarget : canonical (openPC b) = true
  errorCode : r.execute (errorPC b) 6
  errorTarget : canonical (errorPC b) = true
  closeCode : r.execute (closePC b) 6
  closeTarget : canonical (closePC b) = true
  setup : Setup.Grants r b s
  setupFree : ∀ p, owned s p → ¬Region (SetupPC b) ShellNonblock.X86_64.image.length p ∧ ¬Region (ShellNonblock.X86_64.api (SetupPC b)) 6 p
  reset : Reset.Grants r b s
  resetFree : ∀ p, owned s p → ¬Region (ResetPC b) ShellNoConnreset.X86_64.image.length p ∧ ¬Region (ShellNoConnreset.X86_64.api (ResetPC b)) 6 p
  aligned : (context s).toNat % 8 = 0
  extent : (context s).toNat + 8 ≤ 2^64
  independent : ∀ p, Region (context s) 8 p → ¬body s p ∧ ¬work s p
  stackFree : ∀ p, body s p → ¬transient s p
  contextR : r.read (context s) 8
  contextW : r.write (context s) 8
  stack : r.read (slot s) 8 ∧ r.write (slot s) 8
  push : r.read (outerLink s) 8 ∧ r.write (outerLink s) 8
  home : r.write (frame s) 32
  separate : ∀ p, owned s p → ¬Region b image.length p ∧ ¬Region s.regs.rsp 8 p ∧
    ¬Region (openPC b) 6 p ∧ ¬Region (errorPC b) 6 p ∧ ¬Region (closePC b) 6 p

def BindRun (r : Rights) (b : Word) (s : Cpu) (post : Post) :=
    ∃ u, Single r b s (launchTrace b s) u ∧ SocketReady r b u (request .windows (family s)) ∧
    ∀ v err, Reply u v →
      if returned v = invalid then
        opened (returned v) err = Next.lookup none err ∧
        ∃ z, Single r b v (rejectTrace b s) z ∧
          Recover r b s post z none err ((launchTrace b s).length + 1 + (rejectTrace b s).length)
      else
        opened (returned v) err = .configure (returned v) ∧
        ∃ z, Single r b v (admitTrace b s) z ∧
          Configure r b s post z (returned v) ((launchTrace b s).length + 1 + (admitTrace b s).length)

end Libp2p.ShellUdpSocket.X86_64.Windows

namespace Libp2p.ShellBind.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


def Temporary (s : Cpu) (q : Request) (x : Word) :=
  (stack s x ∧ ¬∃ j : Nat, 248 ≤ j ∧ j+8 ≤ 296 ∧ Region (frame s+word j) 8 x) ∨ extra s q x

def ReadyArgs (s : Cpu) (u : Cpu) :=
  u.regs.rdi = frame s + 0

abbrev Next := Word → Cpu → Prop

structure ServiceMap (r : Rights) (b : Word) (s : Cpu) (q : Request) : Prop where
  grant : ∀ u : Cpu, reachableMemory s q u.mem → ReadyArgs s u →
    u.regs.rsp = link s → ret u = openSocketRet b →
    ShellUdpSocket.X86_64.Windows.BindMapping r (openSocketPC b) u
  footprint : ∀ u : Cpu, ReadyArgs s u → u.regs.rsp = link s →
    ∀ x, ShellUdpSocket.X86_64.Windows.owned u x → Temporary s q x

def Opened (r : Rights) (b : Word) (s : Cpu) (q : Request) (u : Cpu) (next : Next) :=
  ReadyArgs s u ∧ ShellUdpSocket.X86_64.Windows.family u = family .windows q ∧
    ShellUdpSocket.X86_64.Windows.Boundary r (openSocketPC b) u ∧
    ShellUdpSocket.X86_64.Windows.BindRun r (openSocketPC b) u
      (fun base entry t ans _ =>
        base = openSocketPC b → entry = u →
        ShellUdpSocket.X86_64.Windows.Preserved u t ∧ ShellUdpSocket.X86_64.Windows.Output u t ans ∧ next ans.result t)

end Libp2p.ShellBind.X86_64.Windows
