import Models.GSIDontWantARM64Segments

namespace Libp2p.GSIDontWant.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


def spilled (s : State) (a : Word) (n : Nat) (d : Word) (m : Memory) :=
  let m := Memory.write64 m (frame s+32) (word n)
  let m := Memory.write64 m (frame s+40) a
  Memory.write64 m (frame s+48) d

def prepared (s : State) (a : Word) (n : Nat) (d : Word) (m : Memory) :=
  Memory.write64 (spilled s a n d m) (arg s+48+40) a

def passed (_b : Word) (s : State) (a : Word) (n : Nat) (d : Word) (m : Memory) :=
  prepared s a n d m

def submit (b : Word) (s : State) (a : Word) (n : Nat) (d : Word) (x : Entry) (m : Memory) :=
  let t := ({s with sp := frame s, mem := passed b s a n d m} : State)
  let u := ((t.writeReg64 .x1 (arg s+48)).writeReg64 .x29 (frame s)).writeReg64 .lr (b+176)
  GSSendIds.ARM64.result (b-65664) u x.packet

def next (b : Word) (s : State) (q : Request) (a : Word) (n : Nat) (d : Word) (x : Entry) (m : Memory) :=
  if eligible q a x then submit b s a n d x m else m

def result (b : Word) (s : State) (q : Request) :=
  if active q then reference (submit b s) q q.start q.first q.rows (saved s) else saved s

structure AtCall (s t : State) (target back p src : Word) (m : Memory) : Prop where
  pc : t.pc = target
  running : t.status = .Running
  sp : t.sp = frame s
  ret : t.readReg64 .lr = back
  state : ptr t = p
  input : arg t = src
  mem : t.mem = m

structure RowAt (b : Word) (s : State) (q : Request) (a d : Word) (x : Entry) (n : Nat) (m : Memory) : Prop where
  fields : Row (Memory.read64 m) (ptr s) a d x
  tagR : s.mem.canRead (ptr s+a) 8 = true
  flagsR : s.mem.canRead (ptr s+a+72) 8 = true
  streamR : s.mem.canRead (ptr s+a+80) 8 = true
  memberR : s.mem.canRead (ptr s+d) 8 = true
  invoke : eligible q a x → ∀ u, AtCall s u (b-65664) (b+176) (ptr s) (arg s+48)
    (passed b s a n d m) → GSSendIds.ARM64.CallBoundary (b-65664) u x.packet

def RowsAt (b : Word) (s : State) (q : Request) : Word → Word → List Entry → Memory → Prop
  | _, _, [], _ => True
  | a, d, x::xs, m => RowAt b s q a d x (xs.length+1) m ∧
    RowsAt b s q (a+184) (d+q.stride) xs (next b s q a (xs.length+1) d x m)

structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  code : HasImage b s.mem
  extent : 65664 ≤ b.toNat ∧ b.toNat + 228 ≤ 2^64
  start : s.pc = b
  running : s.status = .Running
  valid : Valid q
  fields : Header s.mem.read64 (ptr s) (arg s) q
  stackAlignment : s.sp.toNat % 16 = 0
  stackSpace : 160 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 80 → s.mem.canRead (frame s+word i) 8 = true ∧ s.mem.canWrite (frame s+word i) 8 = true
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 57, s.readReg64 .lr ≠ b+word (4 * i.val)
  eventSpan : (arg s).toNat + 196760 ≤ 2^64
  stateSpan : (ptr s).toNat + q.size ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Contains b 228 a ∧ ¬Contains (arg s) 48 a ∧
    ¬Contains (s.readReg64 .lr) 4 a
  stackApart : ∀ a, localBytes s a → ¬Contains (ptr s) q.size a
  stateRights : ∀ i, i+8 ≤ q.size → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  reserved : ∀ x, localBytes s x → ¬edits s q x
  unaliased : ∀ x, Contains (ptr s) q.size x → ¬Contains (arg s) 196760 x
  depth : ∀ x, nested s x → ¬Contains (ptr s) q.size x ∧ ¬Contains (arg s) 196760 x
  thresholdR : s.mem.canRead (ptr s+1168) 8 = true
  startR : s.mem.canRead (ptr s+1328) 8 = true
  countR : s.mem.canRead (ptr s+1336) 8 = true
  lengthR : s.mem.canRead (arg s) 8 = true
  senderR : s.mem.canRead (arg s+8) 8 = true
  firstR : s.mem.canRead (arg s+16) 8 = true
  strideR : s.mem.canRead (arg s+24) 8 = true
  maskR : s.mem.canRead (arg s+32) 8 = true
  destW : s.mem.canWrite (arg s+48+40) 8 = true
  rows : active q → RowsAt b s q q.start q.first q.rows (saved s)

inductive Block where
  | code (a d : Word) (path : List (Fin 57))
  | transmit (x : Entry)

def Piece (b : Word) (s : State) (u v : State) : Block → Prop
  | .code a d xs => Part b s a d xs u v
  | .transmit x => ptr u = ptr s ∧ arg u = arg s+48 ∧ u.sp = frame s ∧
      GSSendIds.ARM64.CallBoundary (b-65664) u x.packet ∧ GSSendIds.ARM64.Run (b-65664) u v x.packet

def Chain (b : Word) (s u v : State) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece b s u w k ∧ Chain b s w v ks

def gates (q : Request) (a d : Word) (x : Entry) : List Block :=
  .code a d senderPath ::
  if a = q.sender then [] else .code a d tagPath ::
  if tag x ≠ 1 then [] else .code a d flagsPath ::
  if caps x ≠ 10 then [] else .code a d streamPath ::
  if x.packet.push.outbound = -1 then [] else .code a d memberPath ::
  if sub x ≠ 3 then [] else [.code a d partialPath]

def delivery (q : Request) (a d : Word) (x : Entry) : List Block :=
  if eligible q a x then [.code a d sendPath,.transmit x,.code a d restorePath] else []

def scan (q : Request) : Word → Word → List Entry → List Block
  | a, d, [] => [.code a d testPath]
  | a, d, x::xs => .code a d testPath :: (gates q a d x ++ delivery q a d x ++
      (.code a d advancePath :: scan q (a+184) (d+q.stride) xs))

def route (q : Request) : List Block :=
  .code 0 0 startPath :: (if q.threshold = 0 then [] else [.code 0 0 thresholdPath]) ++
  (if active q then .code 0 0 beginScanPath :: scan q q.start q.first q.rows else []) ++
  [.code 0 0 exitPath]

def Run (b : Word) (s t : State) (q : Request) := Chain b s s t (route q)

end Libp2p.GSIDontWant.ARM64
