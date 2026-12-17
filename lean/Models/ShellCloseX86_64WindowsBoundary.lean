import Models.ShellWsaEndX86_64Contract
import Models.ShellCloseX86_64WindowsContract
namespace Libp2p.ShellClose.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def context (s : Cpu) := s.regs.rdi
def size (s : Cpu) := s.mem.readSize .q (context s)
def capacity (s : Cpu) := (s.mem.readSize .q (context s+8)).toNat
def stride (s : Cpu) := s.mem.readSize .q (context s+24)
def entries (s : Cpu) := s.mem.readSize .q (context s+88)
def started (s : Cpu) := s.mem.readSize .q (context s+72)
def descriptors (s : Cpu) :=
  sockets (s.mem.readSize .q) 0 24 (context s+40) ++
  sockets (s.mem.readSize .q) (stride s) (capacity s) (context s+entries s)
def frame (s : Cpu) := s.regs.rsp-72
def link (s : Cpu) := frame s - 8
def api (b : Word) := b+232336
def resume (b : Word) := b+108
def body (s : Cpu) (p : Word) := Region (link s) 80 p
def output (s : Cpu) (p : Word) := Region (context s) (size s).toNat p
def startBase (b : Word) := b-6512
def native (s : Cpu) (p : Word) := Region (link s - 48) 48 p
def stack (s : Cpu) (p : Word) := body s p ∨ native s p
def owned (s : Cpu) (p : Word) := stack s p ∨ output s p

structure Boundary (r : Rights) (b : Word) (s : Cpu) : Prop where
  bounds : (context s).toNat % 8 = 0 ∧ 8 ≤ (size s).toNat ∧ (context s).toNat + (size s).toNat ≤ 2^64
  stackFree : ∀ p, stack s p → ¬output s p
  header : 264 ≤ (size s).toNat
  count : 0 < capacity s ∧ capacity s ≤ 65536
  step : 32 ≤ (stride s).toNat ∧ (stride s).toNat % 8 = 0
  startOffset : 264 ≤ (entries s).toNat ∧ (entries s).toNat % 8 = 0
  span : (entries s).toNat + capacity s * (stride s).toNat ≤ (size s).toNat
  unique : (released (descriptors s)).Nodup
  exclusive : ∀ fd ∈ released (descriptors s), fd ≠ noneSocket
  flag : started s = 0 ∨ started s = 1
  read : ∀ j, j+8 ≤ (size s).toNat → r.read (context s+word j) 8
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
  separate : ∀ p, owned s p → ¬Region b 169 p ∧ ¬Region s.regs.rsp 8 p
  stackExtent : 128 ≤ s.regs.rsp.toNat
  scratch : ∀ j, j+8 ≤ 72 → r.read (frame s+word j) 8 ∧
    r.write (frame s+word j) 8
  linkW : r.write (link s) 8
  linkR : r.read (link s) 8
  startTarget : canonical (startBase b) = true
  home : r.write (frame s) 32
  apiCode : r.execute (api b) 6
  apiExtent : (api b).toNat + 6 ≤ 2^64
  apiFree : ∀ p, owned s p → ¬Region (api b) 6 p
  apiTarget : canonical (api b) = true

end Libp2p.ShellClose.X86_64.Windows
