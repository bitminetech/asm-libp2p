import Models.MsIsARM64
import Reference.MsIs
import Requirements.ByteComparisonARM64Equal

namespace Libp2p.MsIs.ARM64

open Arm64 Discv5.Baseline
open ByteEquality.ARM64 (Event DataAccess AccessFits)
open ByteComparison.ARM64 (platform)
open Copy.ARM64 (Peer)
open VarintLength.ARM64 (applyStateWrites)

def record (s : State) : Address := s.readReg64 .x0
def rightBase (s : State) : Address := s.readReg64 .x1
def length (s : State) : Address := s.readReg64 .x2
def output (s : State) : Address := s.readReg64 .x3
def frameEnd (s : State) : Address := s.sp - 64
def protectedStack (s : State) : Region := ⟨s.sp - 80, 80⟩
def stackWord (s : State) (i : Nat) : Address := (protectedStack s).base + BitVec.ofNat 64 (8 * i)
def resume (base : Address) : Address := base + 68
def count (s : State) : Address := s.mem.read64 (length s)
def held (s : State) : Address := s.mem.read64 (record s + 8)
def header (s : State) : Address := s.mem.read64 (record s + 16)
def leftBase (s : State) : Address := record s + 24

def recordRegion (s : State) : Region := ⟨record s, 160⟩
def leftRegion (s : State) : Region := ⟨leftBase s, bufferBytes⟩
def rightRegion (s : State) : Region :=
  ⟨rightBase s, if (count s).toNat ≤ maximumComparedBytes then (count s).toNat else 0⟩
def lengthRegion (s : State) : Region := ⟨length s, 8⟩
def resultRegion (s : State) : Region := ⟨output s, 8⟩

def codeRegions (base : Address) : List Region :=
  [⟨base, 80⟩, ⟨callee base, 92⟩, ⟨ByteComparison.ARM64.callee (callee base), 144⟩]

structure Entry (base : Address) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  wrapper : ImageLoaded base s.mem
  compare : ByteComparison.ARM64.ImageLoaded (callee base) s.mem
  bytes : ByteEquality.ARM64.ImageLoaded (ByteComparison.ARM64.callee (callee base)) s.mem
  stackLower : 80 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  recordAligned : (record s).toNat % 8 = 0
  countAligned : (length s).toNat % 8 = 0
  rightAligned : (rightBase s).toNat % 8 = 0
  resultAligned : (output s).toNat % 8 = 0
  recordValid : (recordRegion s).Valid
  countValid : (lengthRegion s).Valid
  rightValid : (rightRegion s).Valid
  resultValid : (resultRegion s).Valid
  validCode : ∀ r ∈ codeRegions base, r.Valid
  codeDisjoint : (codeRegions base).Pairwise Region.Disjoint
  returnOutside : ∀ r ∈ codeRegions base, ¬ r.Contains (s.readReg64 .lr)
  framePrivate : ∀ r ∈ [recordRegion s, lengthRegion s, rightRegion s, resultRegion s] ++
    codeRegions base, (protectedStack s).Disjoint r
  resultPrivate : ∀ r ∈ [recordRegion s, lengthRegion s, rightRegion s] ++
    codeRegions base, (resultRegion s).Disjoint r
  lengthReadable : s.mem.canRead (length s) 8 = true
  headerReadable : s.mem.canRead (record s + 8) 8 = true ∧ s.mem.canRead (record s + 16) 8 = true
  leftReadable : ∀ i < bufferBytes, s.mem.canRead (leftBase s + BitVec.ofNat 64 i) 1 = true
  rightReadable : ∀ i < (rightRegion s).size, s.mem.canRead (rightBase s + BitVec.ofNat 64 i) 1 = true
  resultWritable : s.mem.canWrite (output s) 8 = true
  stackReadable : ∀ i : Fin 10, s.mem.canRead (stackWord s i.val) 8 = true
  stackWritable : ∀ i : Fin 10, s.mem.canWrite (stackWord s i.val) 8 = true

def result (s : State) : Address :=
  ByteEquality.ARM64.resultValue
    (isMatch (held s).toNat (header s).toNat (count s).toNat
      (ByteEquality.ARM64.snapshot s.mem (leftRegion s))
      (ByteEquality.ARM64.snapshot s.mem (rightRegion s)))

def prefixMemory (s : State) : Memory :=
  ((s.mem.write64 (stackWord s 2) (s.readReg64 .x29)).write64
    (stackWord s 3) (s.readReg64 .lr)).write64 (output s) 0

def jobWords (s : State) : List Address :=
  [136, header s, count s, 0, held s - header s, count s]

def callMemory (s : State) : Memory :=
  (jobWords s).zipIdx.foldl (fun m (value, i) => m.write64 (stackWord s (i + 4)) value)
    (prefixMemory s)

def calleeInput (base : Address) (s : State) : State :=
  let entered := (s.setMem (callMemory s)).writeReg64 .sp (frameEnd s)
  let entered := entered.writeReg64 .x29 (frameEnd s)
  let entered := entered.writeReg64 (.gpr 9) (count s)
  let entered := entered.writeReg64 (.gpr 10) (header s)
  let entered := entered.writeReg64 (.gpr 11) (held s - header s)
  let entered := entered.writeReg64 (.gpr 12) 136
  let entered := entered.setPState (VarintLength.ARM64.compareFlags (count s) 128)
  let entered := entered.writeReg64 .x2 (rightBase s)
  let entered := entered.writeReg64 .x1 (leftBase s)
  let entered := entered.writeReg64 .x0 (stackWord s 4)
  (entered.writeReg64 .lr (resume base)).setPC (callee base)

def wrapperObserve (base : Address) (s : State) (i : Site) : Event :=
  (pcAt base i, match i.val with
    | 0 => [⟨stackWord s 2, 8, true⟩, ⟨stackWord s 3, 8, true⟩]
    | 2 => [⟨length s, 8, false⟩]
    | 3 => [⟨output s, 8, true⟩]
    | 6 => [⟨record s + 16, 8, false⟩]
    | 7 => [⟨record s + 8, 8, false⟩]
    | 10 => [⟨stackWord s 4, 8, true⟩, ⟨stackWord s 5, 8, true⟩]
    | 11 => [⟨stackWord s 6, 8, true⟩, ⟨stackWord s 7, 8, true⟩]
    | 12 => [⟨stackWord s 8, 8, true⟩, ⟨stackWord s 9, 8, true⟩]
    | 18 => [⟨stackWord s 2, 8, false⟩, ⟨stackWord s 3, 8, false⟩]
    | _ => [])

def trace (base : Address) (s : State) : List Event :=
  let observe := wrapperObserve base s
  ([0, 1, 2, 3, 4, 5] : List Site).map observe ++
  (if (count s).toNat ≤ maximumComparedBytes then
    ([6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] : List Site).map observe ++
      ByteComparison.ARM64.invocationEvents (callee base) (calleeInput base s)
  else []) ++ ([17, 18, 19] : List Site).map observe

def observed (s : State) (i : Instr) : Event :=
  (s.pc, match i with
    | .stp .W64 _ _ mode =>
      let a := (evalAddrMode s mode).1
      [⟨a, 8, true⟩, ⟨a + 8, 8, true⟩]
    | .ldp .W64 _ _ _ mode =>
      let a := (evalAddrMode s mode).1
      [⟨a, 8, false⟩, ⟨a + 8, 8, false⟩]
    | .str w _ mode => [⟨(evalAddrMode s mode).1, w.bytes, true⟩]
    | .ldr _ w _ _ mode => [⟨(evalAddrMode s mode).1, w.bytes, false⟩]
    | _ => [])

def granted (s : State) (i : Instr) : Prop :=
  (∀ a ∈ (observed s i).2,
    (if a.write then s.mem.canWrite a.address a.count else s.mem.canRead a.address a.count) = true) ∧
  (match i with
    | .stp .W64 _ _ m | .ldp .W64 _ _ _ m | .str _ _ m | .ldr _ _ _ _ m =>
      m.baseReg = .sp → s.spAligned = true
    | _ => True)

inductive LocalStep (base : Address) : State → State → Event → Prop
  | fetched {s : State} (i : Site) (live : s.status = .Running) (pc : s.pc = pcAt base i)
      (image : (program base).fetchMem s.mem s.pc = some instructions[i.val]!)
      (permits : granted s instructions[i.val]!) :
      LocalStep base s ((program base).evalInst instructions[i.val]! s) (observed s instructions[i.val]!)

inductive LocalRun (base : Address) : State → List Event → State → Prop
  | done (s : State) : LocalRun base s [] s
  | next : LocalStep base s t e → LocalRun base t es u → LocalRun base s (e :: es) u

inductive Step (base : Address) : State → State → Event → Prop where
  | wrapper : LocalStep base s t e → Step base s t e
  | compare : ByteComparison.ARM64.ObservedStep (callee base) e s t → Step base s t e

inductive Run (base : Address) : List Event → State → State → Prop where
  | done (s : State) : Run base [] s s
  | next : Step base s t e → Run base es t u → Run base (e :: es) s u

inductive Scheduled (base : Address) : List (List Peer) → List Event → State → State → Prop where
  | done (s : State) (last : List Peer) : Scheduled base [last] [] s (applyStateWrites s last)
  | next (first : List Peer) {s t u e es later} :
      Step base (applyStateWrites s first) t e → Scheduled base later es t u →
      Scheduled base (first :: later) (e :: es) s u

def Stable (s t : State) : Prop :=
  platform t = platform s ∧
    ∀ r : BitVec 5, 19 ≤ r.toNat ∧ r.toNat < 29 → t.regs.read r = s.regs.read r

def Granted (s : State) (a : DataAccess) : Prop :=
  AccessFits (protectedStack s) a ∨
    if a.write then AccessFits (resultRegion s) a
    else AccessFits (recordRegion s) a ∨ AccessFits (lengthRegion s) a ∨ AccessFits (rightRegion s) a

structure SamePublic (s t : State) : Prop where
  recordBase : record s = record t
  right : rightBase s = rightBase t
  len : length s = length t
  out : output s = output t
  stack : s.sp = t.sp
  countWord : count s = count t
  headerWord : (count s).toNat ≤ maximumComparedBytes → header s = header t
  heldWord : (count s).toNat ≤ maximumComparedBytes → held s = held t

end Libp2p.MsIs.ARM64
