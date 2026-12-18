import Models.ShellFlushPlan
import Models.ShellFlushX86_64WindowsContract
namespace Libp2p.ShellFlush.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


def Held (s t : Cpu) :=
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
    t.mxcsr &&& 0xffffffc0#32 = s.mxcsr &&& 0xffffffc0#32

def context (s : Cpu) := s.regs.rdi
def events (s : Cpu) := s.regs.rsi
def used (s : Cpu) := (s.mem.readSize .q (context s+24)).toNat
def payload (s : Cpu) := context s + 32
def frame (s : Cpu) := s.regs.rsp-152
def desc (s : Cpu) := frame s+48
def link (s : Cpu) := frame s-8
def low (s : Cpu) := frame s-56
def entry (s : Cpu) (x : Word) := Region (context s) (32+used s) x
def stack (s : Cpu) (x : Word) := Region (low s) 208 x
def output (s : Cpu) (q : ShellConnEvent.Request) (x : Word) :=
  entry s x ∨ Region (events s) q.extent x
def owned (s : Cpu) (q : ShellConnEvent.Request) (x : Word) := stack s x ∨ output s q x
def api (b : Word) := b+237328
def resume (b : Word) := b+87
def moveBase (b : Word) := b+304
def dropBase (b : Word) := b-112
def eventBase (b : Word) := b-192
def errnoBase (b : Word) := b+237088

structure Boundary (r : Rights) (b : Word) (s : Cpu) (q : ShellConnEvent.Request) (l : ShellDrop.Lease) : Prop where
  limit : used s ≤ 1073741824
  valid : ShellConnEvent.Valid q
  lease : ShellDrop.Eligible l
  socket : s.mem.readSize .q (context s) = l.socket
  handle : s.mem.readSize .q (context s+8) = q.handle
  extent : s.mem.readSize .q (events s) = word q.extent
  offset : s.mem.readSize .q (events s+8) = word q.offset
  count : s.mem.readSize .q (events s+16) = word q.count
  bounds : (context s).toNat % 8 = 0 ∧ (context s).toNat + 32 + used s < 2^64
  eventBounds : (events s).toNat % 8 = 0 ∧ (events s).toNat + q.extent ≤ 2^64
  stackFree : ∀ p, stack s p → ¬output s q p
  distinct : ∀ p, entry s p → ¬Region (events s) q.extent p
  read : ∀ j, j+8 ≤ 32 → r.read (context s+word j) 8
  write : r.write (context s+24) 8
  header : ∀ j, j+8 ≤ 24 → r.read (events s+word j) 8
  data : ∀ j n, j+n ≤ used s → r.read (payload s+word j) n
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
  separate : ∀ p, owned s q p → ¬Region b 296 p ∧ ¬Region s.regs.rsp 8 p
  stackExtent : 208 ≤ s.regs.rsp.toNat
  scratch : ∀ j, j+8 ≤ 152 → r.read (frame s+word j) 8 ∧
    r.write (frame s+word j) 8
  linkW : r.write (link s) 8
  linkR : r.read (link s) 8
  home : r.write (frame s) 32
  apiCode : r.execute (api b) 6
  apiExtent : (api b).toNat + 6 ≤ 2^64
  apiFree : ∀ p, owned s q p → ¬Region (api b) 6 p
  apiTarget : canonical (api b) = true
  errorCode : r.execute (errnoBase b) 6
  errorExtent : (errnoBase b).toNat + 6 ≤ 2^64
  errorFree : ∀ p, owned s q p → ¬Region (errnoBase b) 6 p
  errorTarget : canonical (errnoBase b) = true

end Libp2p.ShellFlush.X86_64.Windows
