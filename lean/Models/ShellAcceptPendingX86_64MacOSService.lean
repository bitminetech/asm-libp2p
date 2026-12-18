import Requirements.ShellAcceptOneX86_64MacOSEqual
import Models.ShellAcceptPendingX86_64MacOSAccess
namespace Libp2p.ShellAcceptOne.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

structure PendingMapping (r : Rights) (τ : Word) (b : Word) (s : Cpu) : Prop where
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
  placement : 256 ≤ b.toNat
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
  stackFree : ∀ p, body s p → ¬allowedWrites τ s p
  buffers : ∀ p, peerArea s p → ¬transient τ s p
  distinct : ∀ p, Region (peerPtr s) 128 p → ¬Region (lengthPtr s) 8 p
  addressLayout : (peerPtr s).toNat % 8 = 0 ∧ (peerPtr s).toNat + 128 ≤ 2^64
  lengthLayout : (lengthPtr s).toNat % 8 = 0 ∧ (lengthPtr s).toNat + 8 ≤ 2^64
  addressW : r.write (peerPtr s) 128
  lengthR : r.read (lengthPtr s) 4
  lengthW : r.write (lengthPtr s) 4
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

def PendingRun (r : Rights) (τ : Word) (b : Word) (s : Cpu) (post : Mem → Post) :=
    ∃ u, Single r b s (launchTrace b s) u ∧ SocketReady r b u (request (listener s) (peerPtr s) (lengthPtr s)) ∧
    ∀ v err, AcceptReply τ s u v →
      if returned v = invalid then
        opened (returned v) err = Next.lookup none err ∧
        ∃ z, Single r b v (rejectTrace b s) z ∧
          Recover r τ b s (post v.mem) z none err ((launchTrace b s).length + 1 + (rejectTrace b s).length)
      else
        opened (returned v) err = .configure (returned v) ∧
        (returned v ≠ listener s ∧ v.mem.readSize .q (lengthPtr s) ≤ 128) ∧
        ∃ z, Single r b v (admitTrace b s) z ∧
          Configure r τ b s (post v.mem) z (returned v) ((launchTrace b s).length + 1 + (admitTrace b s).length)

end Libp2p.ShellAcceptOne.X86_64.MacOS

namespace Libp2p.ShellAcceptPending.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


def dest (s : Cpu) (q : Request) := events s+word q.cursor

def Temporary (s : Cpu) (q : Request) (x : Word) :=
  (stack s x ∧ ¬∃ j : Nat, 248 ≤ j ∧ j+8 ≤ 296 ∧ Region (frame s+word j) 8 x) ∨ extra s q x

def Unpublished (s : Cpu) (q : Request) (m : Mem) :=
  ∀ x, ¬stack s x → ¬extra s q x → m.read x = s.mem.read x

def ReadyArgs (s : Cpu) (_q : Request) (u : Cpu) :=
  u.regs.rdi = desc s + 136 ∧
  u.regs.rsi = desc s ∧ u.regs.rdx = desc s + 128

abbrev Next := Reply → Cpu → Prop

structure ServiceMap (r : Rights) (b : Word) (s : Cpu) (q : Request) : Prop where
  grant : ∀ u : Cpu, reachableMemory s q u.mem → ReadyArgs s q u →
    u.regs.rsp = link s → ret u = acceptRet b →
    ShellAcceptOne.X86_64.MacOS.PendingMapping r q.errnoCell (acceptPC b) u
  footprint : ∀ u : Cpu, ReadyArgs s q u → u.regs.rsp = link s →
    ∀ x, ShellAcceptOne.X86_64.MacOS.owned q.errnoCell u x → Temporary s q x

def Opened (r : Rights) (b : Word) (s : Cpu) (q : Request) (u : Cpu) (next : Next) :=
  ReadyArgs s q u ∧ ShellAcceptOne.X86_64.MacOS.listener u = q.listener ∧
    ShellAcceptOne.X86_64.MacOS.Boundary r q.errnoCell (acceptPC b) u ∧
    ShellAcceptOne.X86_64.MacOS.PendingRun r q.errnoCell (acceptPC b) u
      (fun snap τ base entry t ans _ =>
        τ = q.errnoCell → base = acceptPC b → entry = u →
        ShellAcceptOne.X86_64.MacOS.Preserved u t ∧ ShellAcceptOne.X86_64.MacOS.Output u t ans ∧
        ShellAcceptOne.X86_64.MacOS.PeerEq u snap t.mem ∧
        ((ans.result.toNat < 2^63 → (sourceValue s snap).extent.toNat ≤ 128) →
          next ⟨ans.result,sourceValue s snap⟩ t))

end Libp2p.ShellAcceptPending.X86_64.MacOS
