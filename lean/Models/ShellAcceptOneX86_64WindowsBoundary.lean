import Models.ShellAcceptOneX86_64WindowsContract
import Models.ShellNonblockX86_64Contract
namespace Libp2p.ShellAcceptOne.X86_64.Windows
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

def frame (s : Cpu) := s.regs.rsp-40
def slot (s : Cpu) := frame s+32
def outerLink (s : Cpu) := frame s-8
def SetupPC (b : Word) := b-176
def SetupRet (b : Word) := b+42
namespace Setup
def frame (s : Cpu) := (outerLink s) - 40
def link (s : Cpu) := frame s - 8
def arg (s : Cpu) := frame s + 32
def field (s : Cpu) := (context s)

def privateBytes (s : Cpu) (a : Val) :=
  Region (link s) 8 a ∨ Region (frame s) 32 a ∨ Region (arg s) 8 a

structure Grants (r : Rights) (b : Word) (s : Cpu) : Prop where
  codeImage : ShellNonblock.X86_64.ImageLoaded (SetupPC b) s.mem
  code : ShellNonblock.X86_64.CodeRights r (SetupPC b)
  targets : ∀ i ∈ ShellNonblock.X86_64.offsets, canonical ((SetupPC b)+word i) = true
  codeExtent : (SetupPC b).toNat + ShellNonblock.X86_64.image.length ≤ 2^64
  apiCode : r.execute (ShellNonblock.X86_64.api (SetupPC b)) 6
  apiTarget : canonical (ShellNonblock.X86_64.api (SetupPC b)) = true
  alignedStack : (outerLink s).toNat % 16 = 8
  stackExtent : 48 ≤ (outerLink s).toNat
  retSlot : (outerLink s).toNat + 8 ≤ 2^64
  canonicalRet : canonical (SetupRet b) = true
  externalReturn : ∀ off ∈ ShellNonblock.X86_64.offsets, (SetupPC b) + word off ≠ (SetupRet b)
  retR : r.read (outerLink s) 8
  bounds : (context s).toNat + 8 ≤ 2^64
  aligned : (context s).toNat % 8 = 0
  fieldR : r.read (field s) 8
  slot : r.read (arg s) 8 ∧ r.write (arg s) 8
  nativeStack : r.read (link s) 8 ∧ r.write (link s) 8 ∧ r.write (frame s) 32
  separate : ∀ a, privateBytes s a → ¬Region (SetupPC b) ShellNonblock.X86_64.image.length a ∧ ¬Region (outerLink s) 8 a ∧ ¬Region (ShellNonblock.X86_64.api (SetupPC b)) 6 a
  independent : ∀ a, privateBytes s a → ¬Region (context s) 8 a

end Setup

def openPC (b : Word) := b+238656
def openRet (b : Word) := b+23
def errorPC (b : Word) := b+238544
def errorRet (b : Word) := b+52
def closePC (b : Word) := b+238608
def closeRet (b : Word) := b+79
def body (s : Cpu) (p : Word) := Region (slot s) 8 p
def work (s : Cpu) (p : Word) :=
  Setup.privateBytes s p ∨ Region (outerLink s) 8 p ∨ Region (frame s) 32 p
def transient (s : Cpu) (p : Word) := Region (context s) 8 p ∨ work s p
def allowedWrites (s : Cpu) (p : Word) := transient s p ∨ peerArea s p
def owned (s : Cpu) (p : Word) := body s p ∨ allowedWrites s p

structure Boundary (r : Rights) (b : Word) (s : Cpu) : Prop where
  codeImage : ImageLoaded b s.mem
  entry : s.rip = b
  live : s.ms = none
  code : CodeRights r b
  targets : ∀ i ∈ offsets, canonical (b+word i) = true
  codeExtent : b.toNat + image.length ≤ 2^64
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackExtent : 96 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  retR : r.read s.regs.rsp 8
  placement : 176 ≤ b.toNat
  openCode : r.execute (openPC b) 6
  openTarget : canonical (openPC b) = true
  errorCode : r.execute (errorPC b) 6
  errorTarget : canonical (errorPC b) = true
  closeCode : r.execute (closePC b) 6
  closeTarget : canonical (closePC b) = true
  setup : Setup.Grants r b s
  setupFree : ∀ p, owned s p → ¬Region (SetupPC b) ShellNonblock.X86_64.image.length p ∧ ¬Region (ShellNonblock.X86_64.api (SetupPC b)) 6 p
  aligned : (context s).toNat % 8 = 0
  extent : (context s).toNat + 8 ≤ 2^64
  independent : ∀ p, Region (context s) 8 p → ¬body s p ∧ ¬work s p
  stackFree : ∀ p, body s p → ¬allowedWrites s p
  buffers : ∀ p, peerArea s p → ¬transient s p
  distinct : ∀ p, Region (peerPtr s) 128 p → ¬Region (lengthPtr s) 8 p
  addressLayout : (peerPtr s).toNat % 8 = 0 ∧ (peerPtr s).toNat + 128 ≤ 2^64
  lengthLayout : (lengthPtr s).toNat % 8 = 0 ∧ (lengthPtr s).toNat + 8 ≤ 2^64
  size : s.mem.readSize .q (lengthPtr s) = 128
  addressW : r.write (peerPtr s) 128
  lengthR : r.read (lengthPtr s) 4
  lengthW : r.write (lengthPtr s) 4
  contextR : r.read (context s) 8
  contextW : r.write (context s) 8
  stack : r.read (slot s) 8 ∧ r.write (slot s) 8
  push : r.read (outerLink s) 8 ∧ r.write (outerLink s) 8
  home : r.write (frame s) 32
  separate : ∀ p, owned s p → ¬Region b image.length p ∧ ¬Region s.regs.rsp 8 p ∧
    ¬Region (openPC b) 6 p ∧ ¬Region (errorPC b) 6 p ∧ ¬Region (closePC b) 6 p

end Libp2p.ShellAcceptOne.X86_64.Windows
