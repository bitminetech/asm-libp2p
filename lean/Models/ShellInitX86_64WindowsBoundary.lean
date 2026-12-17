import Requirements.ShellLayoutX86_64
import Models.ShellWsaStartX86_64Contract
import Models.ShellInitX86_64WindowsContract
namespace Libp2p.ShellInit.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def context (s : Cpu) := s.regs.rsi
def input (s : Cpu) := s.regs.rdi
def size (s : Cpu) := s.mem.readSize .q (context s)
def params (s : Cpu) := ShellLayout.X86_64.params s
def frame (s : Cpu) := s.regs.rsp-56
def link (s : Cpu) := frame s - 8
def layout (s : Cpu) := frame s
def layoutBase (b : Word) := b-208
def resume (b : Word) := b+17
def body (s : Cpu) (p : Word) := Region (link s) 64 p
def output (s : Cpu) (p : Word) := Region (context s) (size s).toNat p
def startBase (b : Word) := b-1136
def native (s : Cpu) (p : Word) := Region (link s - 464) 464 p
def stack (s : Cpu) (p : Word) := body s p ∨ native s p
def owned (s : Cpu) (p : Word) := stack s p ∨ output s p

structure Boundary (r : Rights) (b : Word) (s : Cpu) : Prop where
  bounds : (context s).toNat % 8 = 0 ∧ 8 ≤ (size s).toNat ∧ (context s).toNat + (size s).toNat ≤ 2^64
  stackFree : ∀ p, stack s p → ¬output s p
  inputFree : ∀ p, owned s p → ¬Region (input s) 16 p
  read : r.read (context s) 8
  write : ∀ j, j+8 ≤ (size s).toNat → r.write (context s+word j) 8
  codeImage : ImageLoaded b s.mem
  start : s.rip = b
  running : s.ms = none
  code : CodeRights r b
  targets : ∀ j ∈ offsets, canonical (b+word j) = true
  codeExtent : b.toNat + image.length ≤ 2^64
  stackAlignment : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ j < image.length, b + word j ≠ ret s
  retR : r.read s.regs.rsp 8
  retX : r.execute (ret s) 1
  separate : ∀ p, owned s p → ¬Region b 171 p ∧ ¬Region s.regs.rsp 8 p
  stackExtent : 528 ≤ s.regs.rsp.toNat
  scratch : ∀ j, j+8 ≤ 56 → r.read (frame s+word j) 8 ∧
    r.write (frame s+word j) 8
  linkW : r.write (link s) 8
  linkR : r.read (link s) 8
  layoutTarget : canonical (layoutBase b) = true
  inputR : ∀ i, i+8 ≤ 16 → r.read (input s+word i) 8
  leafLoaded : ShellLayout.X86_64.ImageLoaded (layoutBase b) s.mem
  leafCodeExtent : (layoutBase b).toNat + ShellLayout.X86_64.image.length ≤ 2 ^ 64
  leafFailureTarget : canonical ((layoutBase b) + 105#64) = true
  leafInputAligned : (input s).toNat % 8 = 0
  leafOutputAligned : (layout s).toNat % 8 = 0
  leafStackAligned : (link s).toNat % 16 = 8
  leafInputExtent : (input s).toNat + 16 ≤ 2 ^ 64
  leafOutputExtent : (layout s).toNat + 48 ≤ 2 ^ 64
  leafStackExtent : (link s).toNat + 8 < 2 ^ 64
  leafInputCanonical : ∀ i < 16, canonical ((input s) + BitVec.ofNat 64 i) = true
  leafOutputCanonical : ∀ i < 48, canonical ((layout s) + BitVec.ofNat 64 i) = true
  leafStackCanonical : ∀ i < 8, canonical ((link s) + BitVec.ofNat 64 i) = true
  leafInputSeparate : ∀ i < 16, ∀ j < 48,
    (input s) + BitVec.ofNat 64 i ≠ (layout s) + BitVec.ofNat 64 j
  leafCodeSeparate : ∀ i < ShellLayout.X86_64.image.length, ∀ j < 48,
    (layoutBase b) + BitVec.ofNat 64 i ≠ (layout s) + BitVec.ofNat 64 j
  leafReturnSeparate : ∀ i < 8, ∀ j < 48,
    (link s) + BitVec.ofNat 64 i ≠ (layout s) + BitVec.ofNat 64 j
  leafReturnCanonical : canonical (resume b) = true
  leafReturnOutside : ∀ off ∈ ShellLayout.X86_64.offsets, resume b ≠ (layoutBase b) + BitVec.ofNat 64 off
  leafFree : ∀ p, owned s p → ¬Region (layoutBase b) ShellLayout.X86_64.image.length p
  startTarget : canonical (startBase b) = true

end Libp2p.ShellInit.X86_64.Windows
