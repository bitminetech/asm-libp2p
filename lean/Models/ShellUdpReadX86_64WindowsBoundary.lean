import Models.ShellUdpReadPlan
import Models.ShellWsaEndX86_64Contract
import Models.ShellUdpReadX86_64WindowsContract
namespace Libp2p.ShellUdpRead.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


def Held (s t : Cpu) :=
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
    t.mxcsr &&& 0xffffffc0#32 = s.mxcsr &&& 0xffffffc0#32

def context (s : Cpu) := s.regs.rdi
def events (s : Cpu) := s.regs.rsi
def indexPtr (s : Cpu) := s.regs.rdx
def socketPtr (s : Cpu) (q : Request) := context s+104+word q.index*8
def frame (s : Cpu) := s.regs.rsp-296
def desc (s : Cpu) := frame s+48
def link (s : Cpu) := frame s-8
def low (s : Cpu) := frame s-8
def stack (s : Cpu) (x : Word) := Region (low s) 304 x
def output (s : Cpu) (q : Request) (x : Word) :=
  Region (events s) q.extent x
def owned (s : Cpu) (q : Request) (x : Word) := stack s x ∨ output s q x
def api (b : Word) := b+235472
def resume (b : Word) := b+122
def addressBase (b : Word) := b-2784

structure Boundary (r : Rights) (b : Word) (s : Cpu) (q : Request) : Prop where
  valid : Valid q
  socket : s.mem.readSize .q (socketPtr s q) = q.socket
  index : s.mem.readSize .q (indexPtr s) = word q.index
  extent : s.mem.readSize .q (events s) = word q.extent
  offset : s.mem.readSize .q (events s+8) = word q.offset
  count : s.mem.readSize .q (events s+16) = word q.count
  bounds : (context s).toNat % 8 = 0 ∧ (context s).toNat + 136 ≤ 2^64
  indexBounds : (indexPtr s).toNat % 8 = 0 ∧ (indexPtr s).toNat + 8 ≤ 2^64
  eventBounds : (events s).toNat % 8 = 0 ∧ (events s).toNat + q.extent ≤ 2^64
  stackFree : ∀ p, stack s p → ¬output s q p
  distinct : ∀ p, owned s q p → ¬Region (indexPtr s) 8 p ∧ ¬Region (context s) 136 p
  readIndex : r.read (indexPtr s) 8
  readSocket : r.read (socketPtr s q) 8
  header : ∀ j, j+8 ≤ 24 → r.read (events s+word j) 8
  data : ∀ j n, j+n ≤ q.extent → r.write (events s+word j) n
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
  separate : ∀ p, owned s q p → ¬Region b 219 p ∧ ¬Region s.regs.rsp 8 p
  stackExtent : 304 ≤ s.regs.rsp.toNat
  scratch : ∀ j, j+8 ≤ 296 → r.read (frame s+word j) 8 ∧
    r.write (frame s+word j) 8
  linkW : r.write (link s) 8
  linkR : r.read (link s) 8
  home : r.write (frame s) 32
  apiCode : r.execute (api b) 6
  apiExtent : (api b).toNat + 6 ≤ 2^64
  apiFree : ∀ p, owned s q p → ¬Region (api b) 6 p
  apiTarget : canonical (api b) = true

end Libp2p.ShellUdpRead.X86_64.Windows
