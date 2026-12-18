import Reference.ShellListen
import Models.ShellWsaEndX86_64Contract
import Models.ShellListenX86_64WindowsContract
namespace Libp2p.ShellListen.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


def Held (s t : Cpu) :=
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
    t.mxcsr &&& 0xffffffc0#32 = s.mxcsr &&& 0xffffffc0#32

def context (s : Cpu) := s.regs.rdi
def input (s : Cpu) := s.regs.rsi
def result (s : Cpu) := s.regs.rdx
def slotPtr (s : Cpu) (j : Nat) := context s+word (40+8*j)
def frame (s : Cpu) := s.regs.rsp-296
def desc (s : Cpu) := frame s+48
def link (s : Cpu) := frame s-8
def low (s : Cpu) := frame s-8
def stack (s : Cpu) (x : Word) := Region (low s) 304 x
def output (s : Cpu) (_q : Request) (x : Word) :=
  Region (result s) 40 x
def pending (s : Cpu) (x : Word) := Region (context s+32) 40 x
def extra (s : Cpu) (_q : Request) (x : Word) :=
  Region (frame s-256) 256 x
def owned (s : Cpu) (q : Request) (x : Word) := stack s x ∨ output s q x ∨ pending s x ∨ extra s q x
def openSocketPC (b : Word) := b-2208
def openSocketRet (b : Word) := b+101
def listenOptPC (b : Word) := b+236736
def listenOptRet (b : Word) := b+165
def v6PC (b : Word) := b+236736
def v6Ret (b : Word) := b+219
def sockaddrPC (b : Word) := b-1680
def sockaddrRet (b : Word) := b+240
def bindSocketPC (b : Word) := b+236592
def bindSocketRet (b : Word) := b+261
def listenSocketPC (b : Word) := b+236656
def listenSocketRet (b : Word) := b+278
def localNamePC (b : Word) := b+236624
def localNameRet (b : Word) := b+315
def addressPC (b : Word) := b-1568
def addressRet (b : Word) := b+342
def lastErrorPC (b : Word) := b+236464
def lastErrorRet (b : Word) := b+374
def closeSocketPC (b : Word) := b+236528
def closeSocketRet (b : Word) := b+385

structure Boundary (r : Rights) (b : Word) (s : Cpu) (q : Request) : Prop where
  valid : Valid q
  count : s.mem.readSize .q (context s+32) = word q.count
  familyRead : s.mem.readSize .q (input s) = q.address.family
  portRead : s.mem.readSize .q (input s+8) = q.address.port
  lowRead : s.mem.readSize .q (input s+16) = q.address.lowIP
  highRead : s.mem.readSize .q (input s+24) = q.address.highIP
  bounds : (context s).toNat % 8 = 0 ∧ (context s).toNat + 72 ≤ 2^64
  inputBounds : (input s).toNat % 8 = 0 ∧ (input s).toNat + 32 ≤ 2^64
  resultBounds : (result s).toNat % 8 = 0 ∧ (result s).toNat + 40 ≤ 2^64
  stackFree : ∀ p, stack s p → ¬output s q p
  distinct : ∀ p, stack s p ∨ output s q p ∨ extra s q p → ¬pending s p
  inputFree : ∀ p, owned s q p → ¬Region (input s) 32 p
  resultFree : ∀ p, output s q p → ¬extra s q p
  saveFree : ∀ p, extra s q p → ¬Region (frame s) 296 p
  readFamily : r.read (input s) 8
  counters : r.read (context s+32) 8 ∧
    r.write (context s+32) 8
  table : ∀ j < 4, r.write (slotPtr s j) 8
  data : ∀ j, j+8 ≤ 40 → r.write (result s+word j) 8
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
  separate : ∀ p, owned s q p → ¬Region b 409 p ∧ ¬Region s.regs.rsp 8 p
  stackExtent : 304 ≤ s.regs.rsp.toNat
  scratch : ∀ j, j+8 ≤ 296 → r.read (frame s+word j) 8 ∧
    r.write (frame s+word j) 8
  linkW : r.write (link s) 8
  linkR : r.read (link s) 8
  home : r.write (frame s) 32
  openSocketCode : r.execute (openSocketPC b) 5
  openSocketExtent : (openSocketPC b).toNat + 5 ≤ 2^64
  openSocketFree : ∀ p, owned s q p → ¬Region (openSocketPC b) 5 p
  openSocketTarget : canonical (openSocketPC b) = true
  listenOptCode : r.execute (listenOptPC b) 6
  listenOptExtent : (listenOptPC b).toNat + 6 ≤ 2^64
  listenOptFree : ∀ p, owned s q p → ¬Region (listenOptPC b) 6 p
  listenOptTarget : canonical (listenOptPC b) = true
  v6Code : r.execute (v6PC b) 6
  v6Extent : (v6PC b).toNat + 6 ≤ 2^64
  v6Free : ∀ p, owned s q p → ¬Region (v6PC b) 6 p
  v6Target : canonical (v6PC b) = true
  sockaddrCode : r.execute (sockaddrPC b) 5
  sockaddrExtent : (sockaddrPC b).toNat + 5 ≤ 2^64
  sockaddrFree : ∀ p, owned s q p → ¬Region (sockaddrPC b) 5 p
  sockaddrTarget : canonical (sockaddrPC b) = true
  bindSocketCode : r.execute (bindSocketPC b) 6
  bindSocketExtent : (bindSocketPC b).toNat + 6 ≤ 2^64
  bindSocketFree : ∀ p, owned s q p → ¬Region (bindSocketPC b) 6 p
  bindSocketTarget : canonical (bindSocketPC b) = true
  listenSocketCode : r.execute (listenSocketPC b) 6
  listenSocketExtent : (listenSocketPC b).toNat + 6 ≤ 2^64
  listenSocketFree : ∀ p, owned s q p → ¬Region (listenSocketPC b) 6 p
  listenSocketTarget : canonical (listenSocketPC b) = true
  localNameCode : r.execute (localNamePC b) 6
  localNameExtent : (localNamePC b).toNat + 6 ≤ 2^64
  localNameFree : ∀ p, owned s q p → ¬Region (localNamePC b) 6 p
  localNameTarget : canonical (localNamePC b) = true
  addressCode : r.execute (addressPC b) 5
  addressExtent : (addressPC b).toNat + 5 ≤ 2^64
  addressFree : ∀ p, owned s q p → ¬Region (addressPC b) 5 p
  addressTarget : canonical (addressPC b) = true
  lastErrorCode : r.execute (lastErrorPC b) 6
  lastErrorExtent : (lastErrorPC b).toNat + 6 ≤ 2^64
  lastErrorFree : ∀ p, owned s q p → ¬Region (lastErrorPC b) 6 p
  lastErrorTarget : canonical (lastErrorPC b) = true
  closeSocketCode : r.execute (closeSocketPC b) 6
  closeSocketExtent : (closeSocketPC b).toNat + 6 ≤ 2^64
  closeSocketFree : ∀ p, owned s q p → ¬Region (closeSocketPC b) 6 p
  closeSocketTarget : canonical (closeSocketPC b) = true

end Libp2p.ShellListen.X86_64.Windows
