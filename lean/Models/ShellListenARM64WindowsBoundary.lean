import Reference.ShellListen
import Models.ShellWsaEndARM64Contract
import Models.ShellListenARM64WindowsRun
namespace Libp2p.ShellListen.ARM64.Windows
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
def slotPtr (s : State) (j : Nat) := context s+word (40+8*j)
def frame (s : State) := s.sp-208
def desc (s : State) := frame s+64
def link (s : State) := frame s-8
def low (s : State) := frame s
def stack (s : State) (x : Word) := Contains (low s) 208 x
def output (s : State) (_q : Request) (x : Word) :=
  Contains (result s) 40 x
def pending (s : State) (x : Word) := Contains (context s+32) 40 x
def extra (s : State) (_q : Request) (x : Word) :=
  Contains (frame s-256) 256 x
def owned (s : State) (q : Request) (x : Word) := stack s x ∨ output s q x ∨ pending s x ∨ extra s q x
def openSocketPC (b : Word) := b-2256
def openSocketRet (b : Word) := b+96
def listenOptPC (b : Word) := b+218100
def listenOptRet (b : Word) := b+144
def v6PC (b : Word) := b+218100
def v6Ret (b : Word) := b+184
def sockaddrPC (b : Word) := b-1648
def sockaddrRet (b : Word) := b+200
def bindSocketPC (b : Word) := b+217992
def bindSocketRet (b : Word) := b+216
def listenSocketPC (b : Word) := b+218040
def listenSocketRet (b : Word) := b+236
def localNamePC (b : Word) := b+218016
def localNameRet (b : Word) := b+268
def addressPC (b : Word) := b-1536
def addressRet (b : Word) := b+292
def lastErrorPC (b : Word) := b+217896
def lastErrorRet (b : Word) := b+332
def closeSocketPC (b : Word) := b+217944
def closeSocketRet (b : Word) := b+344

structure Boundary (b : Word) (s : State) (q : Request) : Prop where
  valid : Valid q
  count : s.mem.read64 (context s+32) = word q.count
  familyRead : s.mem.read64 (input s) = q.address.family
  portRead : s.mem.read64 (input s+8) = q.address.port
  lowRead : s.mem.read64 (input s+16) = q.address.lowIP
  highRead : s.mem.read64 (input s+24) = q.address.highIP
  bounds : (context s).toNat % 8 = 0 ∧ (context s).toNat + 72 ≤ 2^64
  inputBounds : (input s).toNat % 8 = 0 ∧ (input s).toNat + 32 ≤ 2^64
  resultBounds : (result s).toNat % 8 = 0 ∧ (result s).toNat + 40 ≤ 2^64
  stackFree : ∀ p, stack s p → ¬output s q p
  distinct : ∀ p, stack s p ∨ output s q p ∨ extra s q p → ¬pending s p
  inputFree : ∀ p, owned s q p → ¬Contains (input s) 32 p
  resultFree : ∀ p, output s q p → ¬extra s q p
  saveFree : ∀ p, extra s q p → ¬Contains (frame s) 208 p
  readFamily : s.mem.canRead (input s) 8 = true
  counters : s.mem.canRead (context s+32) 8 = true ∧
    s.mem.canWrite (context s+32) 8 = true
  table : ∀ j < 4, s.mem.canWrite (slotPtr s j) 8 = true
  data : ∀ j, j+8 ≤ 40 → s.mem.canWrite (result s+word j) 8 = true
  code : HasImage b s.mem
  start : s.pc = b
  running : s.status = .Running
  codeExtent : b.toNat + 372 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ j : Fin 93, s.readReg64 .lr ≠ b+word (4*j.val)
  separate : ∀ p, owned s q p → ¬Contains b 372 p ∧ ¬Contains (s.readReg64 .lr) 4 p
  stackExtent : 208 ≤ s.sp.toNat
  scratch : ∀ j, j+8 ≤ 208 → s.mem.canRead (frame s+word j) 8 = true ∧
    s.mem.canWrite (frame s+word j) 8 = true
  openSocketCode : s.mem.canExec (openSocketPC b) 4 = true
  openSocketExtent : (openSocketPC b).toNat + 4 ≤ 2^64
  openSocketFree : ∀ p, owned s q p → ¬Contains (openSocketPC b) 4 p
  openSocketAligned : (openSocketPC b).toNat % 4 = 0
  listenOptCode : s.mem.canExec (listenOptPC b) 12 = true
  listenOptExtent : (listenOptPC b).toNat + 12 ≤ 2^64
  listenOptFree : ∀ p, owned s q p → ¬Contains (listenOptPC b) 12 p
  listenOptAligned : (listenOptPC b).toNat % 4 = 0
  v6Code : s.mem.canExec (v6PC b) 12 = true
  v6Extent : (v6PC b).toNat + 12 ≤ 2^64
  v6Free : ∀ p, owned s q p → ¬Contains (v6PC b) 12 p
  v6Aligned : (v6PC b).toNat % 4 = 0
  sockaddrCode : s.mem.canExec (sockaddrPC b) 4 = true
  sockaddrExtent : (sockaddrPC b).toNat + 4 ≤ 2^64
  sockaddrFree : ∀ p, owned s q p → ¬Contains (sockaddrPC b) 4 p
  sockaddrAligned : (sockaddrPC b).toNat % 4 = 0
  bindSocketCode : s.mem.canExec (bindSocketPC b) 12 = true
  bindSocketExtent : (bindSocketPC b).toNat + 12 ≤ 2^64
  bindSocketFree : ∀ p, owned s q p → ¬Contains (bindSocketPC b) 12 p
  bindSocketAligned : (bindSocketPC b).toNat % 4 = 0
  listenSocketCode : s.mem.canExec (listenSocketPC b) 12 = true
  listenSocketExtent : (listenSocketPC b).toNat + 12 ≤ 2^64
  listenSocketFree : ∀ p, owned s q p → ¬Contains (listenSocketPC b) 12 p
  listenSocketAligned : (listenSocketPC b).toNat % 4 = 0
  localNameCode : s.mem.canExec (localNamePC b) 12 = true
  localNameExtent : (localNamePC b).toNat + 12 ≤ 2^64
  localNameFree : ∀ p, owned s q p → ¬Contains (localNamePC b) 12 p
  localNameAligned : (localNamePC b).toNat % 4 = 0
  addressCode : s.mem.canExec (addressPC b) 4 = true
  addressExtent : (addressPC b).toNat + 4 ≤ 2^64
  addressFree : ∀ p, owned s q p → ¬Contains (addressPC b) 4 p
  addressAligned : (addressPC b).toNat % 4 = 0
  lastErrorCode : s.mem.canExec (lastErrorPC b) 12 = true
  lastErrorExtent : (lastErrorPC b).toNat + 12 ≤ 2^64
  lastErrorFree : ∀ p, owned s q p → ¬Contains (lastErrorPC b) 12 p
  lastErrorAligned : (lastErrorPC b).toNat % 4 = 0
  closeSocketCode : s.mem.canExec (closeSocketPC b) 12 = true
  closeSocketExtent : (closeSocketPC b).toNat + 12 ≤ 2^64
  closeSocketFree : ∀ p, owned s q p → ¬Contains (closeSocketPC b) 12 p
  closeSocketAligned : (closeSocketPC b).toNat % 4 = 0

end Libp2p.ShellListen.ARM64.Windows
