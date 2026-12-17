import Models.ShellAcceptOneX86_64MacOSContract
import Models.ShellPrepareX86_64Contract
namespace Libp2p.ShellAcceptOne.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def context (s : Cpu) := s.regs.rdi
def listener (s : Cpu) := s.mem.readSize .q (context s)
def peerPtr (s : Cpu) := s.regs.rsi
def lengthPtr (s : Cpu) := s.regs.rdx
def peerArea (s : Cpu) (p : Word) := Region (peerPtr s) 128 p ∨ Region (lengthPtr s) 8 p
def PeerEq (s : Cpu) (x y : Mem) :=
  ∀ p, peerArea s p → y.read p = x.read p

def frame (s : Cpu) := s.regs.rsp-8
def slot (s : Cpu) := frame s
def outerLink (s : Cpu) := frame s-8
def SetupPC (b : Word) := b-256
def SetupRet (b : Word) := b+41
namespace Setup
def frame (s : Cpu) := (outerLink s)-24
def link (s : Cpu) := frame s-8
def requestPtr (s : Cpu) := (context s)
def output (s : Cpu) := (context s+40)
def body (s : Cpu) (a : Word) := Region (frame s) 8 a ∨ Region (frame s+8) 8 a
def nested (s : Cpu) (a : Word) := Region (link s-8-8) 8 a ∨ Region (link s-8) 8 a
def scratch (s : Cpu) (a : Word) := nested s a ∨ Region (link s) 8 a
def privateBytes (s : Cpu) (a : Word) := body s a ∨ scratch s a
def owned (s : Cpu) (a : Word) := privateBytes s a ∨ Region (output s) 8 a
def inputs (s : Cpu) := [requestPtr s,requestPtr s+8,requestPtr s+16,requestPtr s+24,requestPtr s+32]

structure Grants (r : Rights) (b : Word) (s : Cpu) : Prop where
  codeImage : ShellPrepare.X86_64.ImageLoaded (SetupPC b) s.mem
  code : ShellPrepare.X86_64.CodeRights r (SetupPC b)
  targets : ∀ i ∈ ShellPrepare.X86_64.offsets, canonical ((SetupPC b)+word i) = true
  codeExtent : (SetupPC b).toNat + ShellPrepare.X86_64.image.length + 5 ≤ 2^64
  apiCode : r.execute (ShellPrepare.X86_64.api (SetupPC b)) 5
  apiTarget : canonical (ShellPrepare.X86_64.api (SetupPC b)) = true
  alignedStack : (outerLink s).toNat % 16 = 8
  stackExtent : 48 ≤ (outerLink s).toNat
  retSlot : (outerLink s).toNat + 8 ≤ 2^64
  canonicalRet : canonical (SetupRet b) = true
  externalReturn : ∀ off ∈ ShellPrepare.X86_64.offsets, (SetupPC b) + word off ≠ (SetupRet b)
  retR : r.read (outerLink s) 8
  placement : 48 ≤ (SetupPC b).toNat
  childCode : ShellFcntl.X86_64.ImageLoaded (ShellPrepare.X86_64.child (SetupPC b)) s.mem
  childRights : ShellFcntl.X86_64.CodeRights r (ShellPrepare.X86_64.child (SetupPC b))
  childApi : r.execute (ShellFcntl.X86_64.api (ShellPrepare.X86_64.child (SetupPC b))) 5
  childTargets : ∀ i ∈ ShellFcntl.X86_64.offsets, canonical (ShellPrepare.X86_64.child (SetupPC b)+word i) = true
  childApiTarget : canonical (ShellFcntl.X86_64.api (ShellPrepare.X86_64.child (SetupPC b))) = true
  outside : ∀ first, ∀ i ∈ ShellFcntl.X86_64.offsets, ShellPrepare.X86_64.child (SetupPC b) + word i ≠ ShellPrepare.X86_64.resume (SetupPC b) first
  layout : ∀ p ∈ output s :: inputs s, p.toNat % 8 = 0 ∧ p.toNat+8 ≤ 2^64
  extent : (requestPtr s).toNat + 40 ≤ 2^64
  sources : ∀ p ∈ inputs s, ∀ a, Region p 8 a → ¬owned s a
  outFree : ∀ a, Region (output s) 8 a → ¬privateBytes s a
  stackFree : ∀ a, body s a → ¬scratch s a
  args : ∀ p ∈ inputs s, r.read p 8
  optionRead : r.read (requestPtr s+32) 4
  outR : r.read (output s) 8
  outW : r.write (output s) 8
  stack : ∀ p ∈ [frame s,frame s+8,link s,link s-8,link s-8-8], r.read p 8 ∧ r.write p 8
  linkFree : ∀ a, Region (link s) 8 a → ¬nested s a
  separate : ∀ a, owned s a → ¬Region (SetupPC b) ShellPrepare.X86_64.image.length a ∧ ¬Region (outerLink s) 8 a ∧ ¬Region (ShellPrepare.X86_64.api (SetupPC b)) 5 a
  childFree : ∀ a, owned s a → ¬Region (ShellPrepare.X86_64.child (SetupPC b)) ShellFcntl.X86_64.image.length a ∧
    ¬Region (ShellFcntl.X86_64.api (ShellPrepare.X86_64.child (SetupPC b))) 5 a

end Setup

def openPC (b : Word) := b+92
def openRet (b : Word) := b+16
def errorPC (b : Word) := b+97
def errorRet (b : Word) := b+59
def closePC (b : Word) := b+102
def closeRet (b : Word) := b+85
def options (s : Cpu) := [context s+8,context s+16,context s+24,context s+32]
def body (s : Cpu) (p : Word) := Region (slot s) 8 p
def work (τ : Word) (s : Cpu) (p : Word) :=
  Setup.owned s p ∨ Region (outerLink s) 8 p ∨ Region τ 4 p
def transient (τ : Word) (s : Cpu) (p : Word) := Region (context s) 8 p ∨ work τ s p
def allowedWrites (τ : Word) (s : Cpu) (p : Word) := transient τ s p ∨ peerArea s p
def owned (τ : Word) (s : Cpu) (p : Word) := body s p ∨ allowedWrites τ s p

structure Boundary (r : Rights) (τ : Word) (b : Word) (s : Cpu) : Prop where
  codeImage : ImageLoaded b s.mem
  entry : s.rip = b
  live : s.ms = none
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
  size : s.mem.readSize .q (lengthPtr s) = 128
  addressW : r.write (peerPtr s) 128
  lengthR : r.read (lengthPtr s) 4
  lengthW : r.write (lengthPtr s) 4
  commands : s.mem.readSize .q (context s+8) = 4 ∧ s.mem.readSize .q (context s+16) = 4 ∧
    s.mem.readSize .q (context s+24) = 2 ∧ s.mem.readSize .q (context s+32) = 1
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

end Libp2p.ShellAcceptOne.X86_64.MacOS
