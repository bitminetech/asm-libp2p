import Reference.ShellAcceptPending
import Models.ShellWsaEndX86_64Contract
import Models.ShellAcceptPendingX86_64WindowsContract
namespace Libp2p.ShellAcceptPending.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


def Held (s t : Cpu) :=
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
    t.mxcsr &&& 0xffffffc0#32 = s.mxcsr &&& 0xffffffc0#32

def context (s : Cpu) := s.regs.rdi
def events (s : Cpu) := s.regs.rsi
def indexPtr (s : Cpu) := s.regs.rdx
def slotPtr (s : Cpu) (j : Nat) := context s+word (136+8*j)
def frame (s : Cpu) := s.regs.rsp-296
def desc (s : Cpu) := frame s+48
def link (s : Cpu) := frame s-8
def low (s : Cpu) := frame s-8
def stack (s : Cpu) (x : Word) := Region (low s) 304 x
def output (s : Cpu) (q : Request) (x : Word) :=
  Region (events s) q.extent x
def pending (s : Cpu) (x : Word) := Region (context s+136) 128 x
def extra (s : Cpu) (_q : Request) (x : Word) :=
  Region (frame s-128) 128 x
def owned (s : Cpu) (q : Request) (x : Word) := stack s x ∨ output s q x ∨ pending s x ∨ extra s q x
def acceptPC (b : Word) := b-5952
def acceptRet (b : Word) := b+143
def api (b : Word) := b+232864
def resume (b : Word) := b+207
def addressBase (b : Word) := b-5440

structure Boundary (r : Rights) (b : Word) (s : Cpu) (q : Request) : Prop where
  valid : Valid q
  index : s.mem.readSize .q (indexPtr s) = q.listener
  pointer : indexPtr s = context s+word (40+8*q.index)
  slots : ∀ j < 16, s.mem.readSize .q (slotPtr s j) = q.slots j
  extent : s.mem.readSize .q (events s) = word q.extent
  offset : s.mem.readSize .q (events s+8) = word q.offset
  count : s.mem.readSize .q (events s+16) = word q.count
  bounds : (context s).toNat % 8 = 0 ∧ (context s).toNat + 264 ≤ 2^64
  indexBounds : (indexPtr s).toNat % 8 = 0 ∧ (indexPtr s).toNat + 8 ≤ 2^64
  eventBounds : (events s).toNat % 8 = 0 ∧ (events s).toNat + q.extent ≤ 2^64
  stackFree : ∀ p, stack s p → ¬output s q p
  distinct : ∀ p, stack s p ∨ output s q p ∨ extra s q p → ¬Region (context s) 264 p
  indexFree : ∀ p, owned s q p → ¬Region (indexPtr s) 8 p
  eventFree : ∀ p, output s q p → ¬pending s p ∧ ¬extra s q p
  saveFree : ∀ p, extra s q p → ¬Region (frame s) 296 p
  readIndex : r.read (indexPtr s) 8
  table : ∀ j < 16, r.read (slotPtr s j) 8 ∧ r.write (slotPtr s j) 8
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
  separate : ∀ p, owned s q p → ¬Region b 295 p ∧ ¬Region s.regs.rsp 8 p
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
  openCode : r.execute (acceptPC b) 5
  openExtent : (acceptPC b).toNat + 5 ≤ 2^64
  openFree : ∀ p, owned s q p → ¬Region (acceptPC b) 5 p
  openTarget : canonical (acceptPC b) = true

end Libp2p.ShellAcceptPending.X86_64.Windows
