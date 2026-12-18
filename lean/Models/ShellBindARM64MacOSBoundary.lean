import Reference.ShellBind
import Models.ShellBindARM64MacOSRun
namespace Libp2p.ShellBind.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
def Kept (s t : State) : Prop :=
  (∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat ≤ 29 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
  (∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (t.readVReg128 i).setWidth 64 = (s.readVReg128 i).setWidth 64) ∧
  t.tpidrEl0 = s.tpidrEl0

def Preserved (s t : State) := Kept s t ∧ t.pc = s.readReg64 .lr ∧
  t.sp = s.sp ∧ t.status = .Running



def Held (s t : State) : Prop :=
  (∀ i : BitVec 5, (i.toNat = 18 ∨ (25 ≤ i.toNat ∧ i.toNat ≤ 28)) →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
  (∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (t.readVReg128 i).setWidth 64 = (s.readVReg128 i).setWidth 64) ∧
  t.tpidrEl0 = s.tpidrEl0

def context (s : State) := s.readReg64 .x0
def input (s : State) := s.readReg64 .x1
def result (s : State) := s.readReg64 (.gpr 2)
def slotPtr (s : State) (j : Nat) := context s+word (104+8*j)
def frame (s : State) := s.sp-256
def desc (s : State) := frame s+64
def link (s : State) := frame s-8
def low (s : State) := frame s
def stack (s : State) (x : Word) := Contains (low s) 256 x
def output (s : State) (_q : Request) (x : Word) :=
  Contains (result s) 48 x
def pending (s : State) (x : Word) := Contains (context s+96) 40 x
def extra (s : State) (q : Request) (x : Word) :=
  Contains (frame s-256) 256 x ∨ Contains q.errnoCell 4 x
def owned (s : State) (q : Request) (x : Word) := stack s x ∨ output s q x ∨ pending s x ∨ extra s q x
def openSocketPC (b : Word) := b-2288
def openSocketRet (b : Word) := b+120
def v6PC (b : Word) := b+412
def v6Ret (b : Word) := b+176
def recvBufPC (b : Word) := b+412
def recvBufRet (b : Word) := b+208
def sendBufPC (b : Word) := b+412
def sendBufRet (b : Word) := b+240
def sockaddrPC (b : Word) := b-2144
def sockaddrRet (b : Word) := b+256
def bindSocketPC (b : Word) := b+416
def bindSocketRet (b : Word) := b+272
def localNamePC (b : Word) := b+420
def localNameRet (b : Word) := b+304
def addressPC (b : Word) := b-2032
def addressRet (b : Word) := b+328
def lastErrorPC (b : Word) := b+424
def lastErrorRet (b : Word) := b+372
def closeSocketPC (b : Word) := b+428
def closeSocketRet (b : Word) := b+384

structure Boundary (b : Word) (s : State) (q : Request) : Prop where
  valid : Valid q
  count : s.mem.read64 (context s+96) = word q.count
  familyRead : s.mem.read64 (input s) = q.address.family
  portRead : s.mem.read64 (input s+8) = q.address.port
  lowRead : s.mem.read64 (input s+16) = q.address.lowIP
  highRead : s.mem.read64 (input s+24) = q.address.highIP
  bounds : (context s).toNat % 8 = 0 ∧ (context s).toNat + 136 ≤ 2^64
  inputBounds : (input s).toNat % 8 = 0 ∧ (input s).toNat + 32 ≤ 2^64
  resultBounds : (result s).toNat % 8 = 0 ∧ (result s).toNat + 48 ≤ 2^64
  stackFree : ∀ p, stack s p → ¬output s q p
  distinct : ∀ p, stack s p ∨ output s q p ∨ extra s q p → ¬pending s p
  inputFree : ∀ p, owned s q p → ¬Contains (input s) 32 p
  resultFree : ∀ p, output s q p → ¬extra s q p
  saveFree : ∀ p, extra s q p → ¬Contains (frame s) 256 p
  readFamily : s.mem.canRead (input s) 8 = true
  counters : s.mem.canRead (context s+96) 8 = true ∧
    s.mem.canWrite (context s+96) 8 = true
  table : ∀ j < 4, s.mem.canWrite (slotPtr s j) 8 = true
  data : ∀ j, j+8 ≤ 48 → s.mem.canWrite (result s+word j) 8 = true
  code : HasImage b s.mem
  start : s.pc = b
  running : s.status = .Running
  codeExtent : b.toNat + 412 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ j : Fin 103, s.readReg64 .lr ≠ b+word (4*j.val)
  separate : ∀ p, owned s q p → ¬Contains b 412 p ∧ ¬Contains (s.readReg64 .lr) 4 p
  stackExtent : 256 ≤ s.sp.toNat
  scratch : ∀ j, j+8 ≤ 256 → s.mem.canRead (frame s+word j) 8 = true ∧
    s.mem.canWrite (frame s+word j) 8 = true
  openSocketCode : s.mem.canExec (openSocketPC b) 4 = true
  openSocketExtent : (openSocketPC b).toNat + 4 ≤ 2^64
  openSocketFree : ∀ p, owned s q p → ¬Contains (openSocketPC b) 4 p
  openSocketAligned : (openSocketPC b).toNat % 4 = 0
  v6Code : s.mem.canExec (v6PC b) 4 = true
  v6Extent : (v6PC b).toNat + 4 ≤ 2^64
  v6Free : ∀ p, owned s q p → ¬Contains (v6PC b) 4 p
  v6Aligned : (v6PC b).toNat % 4 = 0
  recvBufCode : s.mem.canExec (recvBufPC b) 4 = true
  recvBufExtent : (recvBufPC b).toNat + 4 ≤ 2^64
  recvBufFree : ∀ p, owned s q p → ¬Contains (recvBufPC b) 4 p
  recvBufAligned : (recvBufPC b).toNat % 4 = 0
  sendBufCode : s.mem.canExec (sendBufPC b) 4 = true
  sendBufExtent : (sendBufPC b).toNat + 4 ≤ 2^64
  sendBufFree : ∀ p, owned s q p → ¬Contains (sendBufPC b) 4 p
  sendBufAligned : (sendBufPC b).toNat % 4 = 0
  sockaddrCode : s.mem.canExec (sockaddrPC b) 4 = true
  sockaddrExtent : (sockaddrPC b).toNat + 4 ≤ 2^64
  sockaddrFree : ∀ p, owned s q p → ¬Contains (sockaddrPC b) 4 p
  sockaddrAligned : (sockaddrPC b).toNat % 4 = 0
  bindSocketCode : s.mem.canExec (bindSocketPC b) 4 = true
  bindSocketExtent : (bindSocketPC b).toNat + 4 ≤ 2^64
  bindSocketFree : ∀ p, owned s q p → ¬Contains (bindSocketPC b) 4 p
  bindSocketAligned : (bindSocketPC b).toNat % 4 = 0
  localNameCode : s.mem.canExec (localNamePC b) 4 = true
  localNameExtent : (localNamePC b).toNat + 4 ≤ 2^64
  localNameFree : ∀ p, owned s q p → ¬Contains (localNamePC b) 4 p
  localNameAligned : (localNamePC b).toNat % 4 = 0
  addressCode : s.mem.canExec (addressPC b) 4 = true
  addressExtent : (addressPC b).toNat + 4 ≤ 2^64
  addressFree : ∀ p, owned s q p → ¬Contains (addressPC b) 4 p
  addressAligned : (addressPC b).toNat % 4 = 0
  lastErrorCode : s.mem.canExec (lastErrorPC b) 4 = true
  lastErrorExtent : (lastErrorPC b).toNat + 4 ≤ 2^64
  lastErrorFree : ∀ p, owned s q p → ¬Contains (lastErrorPC b) 4 p
  lastErrorAligned : (lastErrorPC b).toNat % 4 = 0
  closeSocketCode : s.mem.canExec (closeSocketPC b) 4 = true
  closeSocketExtent : (closeSocketPC b).toNat + 4 ≤ 2^64
  closeSocketFree : ∀ p, owned s q p → ¬Contains (closeSocketPC b) 4 p
  closeSocketAligned : (closeSocketPC b).toNat % 4 = 0

end Libp2p.ShellBind.ARM64.MacOS
