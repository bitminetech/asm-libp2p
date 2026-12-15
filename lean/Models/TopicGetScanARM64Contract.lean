import Models.TopicGetScanARM64
import Models.VarintLengthARM64

namespace Libp2p.TopicGet.Scan.ARM64
open Arm64
open Libp2p.TopicFind
open Libp2p.VarintLength.ARM64 (patchState)

abbrev permitted (s : State) : Instr → Prop
  | .ldr _ width _ _ mode => s.mem.canRead (evalAddrMode s mode).1 width.bytes = true
  | .ldp .W64 false _ _ mode =>
    let addr := (evalAddrMode s mode).1
    s.mem.canRead addr 8 = true ∧ s.mem.canRead (addr + 8) 8 = true
  | .str width _ mode => s.mem.canWrite (evalAddrMode s mode).1 width.bytes = true
  | _ => True

abbrev Word := BitVec 64

def Contains (start : Word) (length : Nat) (p : Word) : Prop :=
  ∃ i : Fin length, p = start + BitVec.ofNat 64 i.val

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 120 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  data : DataAt s.mem.read64 s.mem.read8 (s.readReg64 .x0) (s.readReg64 .x1) q
  table : s.mem.canRead (s.readReg64 .x0 + 1344) 8 = true
  count : s.mem.canRead (s.readReg64 .x0 + 1352) 8 = true
  head : s.mem.canRead (s.readReg64 .x1) 8 = true
  input : ∀ j < q.count, s.mem.canRead (proposal (s.readReg64 .x1) q + BitVec.ofNat 64 j) 1 = true
  row : ∀ i < q.entries.length, let p := record (s.readReg64 .x0) q i
    s.mem.canRead (p+16) 8 = true ∧ s.mem.canRead p 8 = true ∧ ∀ j < 264, s.mem.canRead (p + 24 + BitVec.ofNat 64 j) 1 = true
  write : s.mem.canWrite (s.readReg64 .x2) 8 = true
  requestSpan : (s.readReg64 .x0).toNat + q.extent ≤ 2^64
  requestAlignment : (s.readReg64 .x0).toNat % 8 = 0
  sourceSpan : (s.readReg64 .x1).toNat + 272 ≤ 2^64
  sourceAlignment : (s.readReg64 .x1).toNat % 8 = 0
  outputSpan : (s.readReg64 .x2).toNat + 8 ≤ 2^64
  outputAlignment : (s.readReg64 .x2).toNat % 8 = 0
  stackAlignment : s.sp.toNat % 16 = 0
  separate : ∀ a, Contains (s.readReg64 .x2) 8 a →
    ¬Contains base 120 a ∧ ¬Contains (s.readReg64 .x1) 272 a ∧
      ¬Contains (s.readReg64 .x0) q.extent a ∧ ¬Contains (s.readReg64 .lr) 4 a
  returnOutsideLeaf : ∀ i : Fin 30, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0

inductive Access where
  | read (address : Word) (width : Nat)
  | write (address : Word) (width : Nat)
  deriving DecidableEq

def accesses (s : State) : Instr → List Access
  | .ldr _ width _ _ mode => [.read (evalAddrMode s mode).1 width.bytes]
  | .ldp .W64 false _ _ mode =>
    let address := (evalAddrMode s mode).1
    [.read address 8, .read (address + 8) 8]
  | .str width _ mode => [.write (evalAddrMode s mode).1 width.bytes]
  | _ => []

abbrev Observation := Word × List Access

inductive ObservedStep (base : Word) : State → Observation → State → Prop
  | retire {s : State} (site : Fin 30)
      (running : s.status = .Running)
      (fetch : (program base).fetchMem s.mem s.pc = some instructions[site.val])
      (grant : permitted s instructions[site.val]) :
      ObservedStep base s (s.pc, accesses s instructions[site.val])
        ((program base).evalInst instructions[site.val] s)

inductive ObservedRun (base : Word) : State → List Observation → State → Prop
  | done (s : State) : ObservedRun base s [] s
  | next {s u t : State} {event : Observation} {rest : List Observation}
      (current : ObservedStep base s event u)
      (following : ObservedRun base u rest t) :
      ObservedRun base s (event :: rest) t

def headerTrace (b s p : Word) : List Observation :=
  [(b,[.read (s+1344) 8]),(b+4,[]),(b+8,[.read (s+1352) 8]),(b+12,[.read p 8]),
     (b+16,[]),(b+20,[]),(b+24,[])]

def byteTrace (b l r : Word) (xs ys : Bytes) : List Observation :=
  comparePath [(b+64,[]),(b+68,[])]
    (fun l r => [(b+72,[]),(b+76,[]),(b+80,[.read l 1]),(b+84,[.read r 1]),(b+88,[]),(b+92,[])])
    [(b+96,[]),(b+100,[])] l r xs ys

def loopTrace (b data p : Word) (needle : Bytes) (rows : List Entry) : List Observation :=
  scan needle data [(b+28,[]),(b+32,[]),(b+116,[])]
    (fun p => [(b+28,[]),(b+32,[]),(b+36,[.read (p+16) 8]),(b+40,[.read p 8]),(b+44,[]),(b+48,[]),(b+52,[]),(b+56,[])])
    [(b+60,[])] [(b+64,[]),(b+68,[])]
    (fun l r => [(b+72,[]),(b+76,[]),(b+80,[.read l 1]),(b+84,[.read r 1]),(b+88,[]),(b+92,[])])
    [(b+96,[]),(b+100,[])] [(b+104,[]),(b+108,[]),(b+112,[])] p (rows.map Entry.name)

end Libp2p.TopicGet.Scan.ARM64
