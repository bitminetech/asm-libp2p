import Models.ByteEqualityX86_64Trace
import Models.VarintLengthX86_64Trace
import Proofs.Baseline

namespace Libp2p.ByteEquality.X86_64

open X86 Discv5.Baseline

structure Descriptor where
  leftExtent : Val
  leftOffset : Val
  rightExtent : Val
  rightOffset : Val
  count : Val
  deriving DecidableEq

def descriptor (s : Cpu) : Descriptor :=
  let p := s.regs.rdi
  ⟨s.mem.readSize .q p, s.mem.readSize .q (p + 8), s.mem.readSize .q (p + 16),
   s.mem.readSize .q (p + 24), s.mem.readSize .q (p + 32)⟩

def Descriptor.toJob (j : Descriptor) : Job :=
  ⟨j.leftExtent.toNat, j.leftOffset.toNat, j.rightExtent.toNat, j.rightOffset.toNat, j.count.toNat⟩

def setupSites (j : Descriptor) : List Site :=
  [0, 1, 2, 3] ++ if j.leftExtent.toNat < j.leftOffset.toNat then [] else
  [4, 5, 6, 7] ++ if (j.leftExtent - j.leftOffset).toNat < j.count.toNat then [] else
  [8, 9, 10, 11, 12] ++ if j.rightExtent.toNat < j.rightOffset.toNat then [] else
  [13, 14, 15] ++ if (j.rightExtent - j.rightOffset).toNat < j.count.toNat then [] else
  [16, 17, 18]

def loopSites : List Site := [19, 20, 21, 22, 23, 24, 25, 26, 27]

def byteAt (mem : Mem) (origin : Val) (i : Nat) : BitVec 8 :=
  mem.read (origin + BitVec.ofNat 64 i)

def CodeApart (base out : Val) : Prop :=
  ∀ i < image.length, ∀ j < 8,
    base + BitVec.ofNat 64 i ≠ out + BitVec.ofNat 64 j

def ReturnApart (stack out : Val) : Prop :=
  ∀ i < 8, ∀ j < 8,
    stack + BitVec.ofNat 64 i ≠ out + BitVec.ofNat 64 j

def leftRegion (s : Cpu) : Region := ⟨s.regs.rsi, (descriptor s).leftExtent.toNat⟩
def rightRegion (s : Cpu) : Region := ⟨s.regs.rdx, (descriptor s).rightExtent.toNat⟩

def snapshot (mem : Mem) (span : Region) : ByteArray :=
  ⟨Array.ofFn fun i : Fin span.size => UInt8.ofBitVec (byteAt mem span.base i.val)⟩

theorem snapshot_size (mem : Mem) (span : Region) : (snapshot mem span).size = span.size := by
  simp [snapshot, ByteArray.size]

def outcome (s : Cpu) : Option Bool :=
  evaluate (descriptor s).toJob (snapshot s.mem (leftRegion s)) (snapshot s.mem (rightRegion s))
    (snapshot_size _ _) (snapshot_size _ _)

def resultValue (same : Bool) : Val := if same then 1 else 0

def resultMemory (s : Cpu) : Mem :=
  match outcome s with
  | none => s.mem
  | some same => s.mem.writeSize .q s.regs.rcx (resultValue same)

def expectedStatus (s : Cpu) : Val := if (outcome s).isSome then 0 else 1

def callSites (j : Descriptor) : List Site :=
  setupSites j ++ if j.toJob.Valid then
    (List.replicate j.count.toNat loopSites).flatten ++ [19, 20, 28, 29, 30, 31, 32, 33, 34, 35]
  else [36, 37]

def loopData (left right : Val) (start : Nat) : Nat → List Access
  | 0 => []
  | n + 1 => [(false, left + BitVec.ofNat 64 start, 1),
      (false, right + BitVec.ofNat 64 start, 1)] ++ loopData left right (start + 1) n

def fixedData (job out stack : Val) (site : Site) : List Access :=
  match site.val with
  | 0 => [(false, job, 8)]
  | 1 => [(false, job + 8#64, 8)]
  | 5 => [(false, job + 32#64, 8)]
  | 9 => [(false, job + 16#64, 8)]
  | 10 => [(false, job + 24#64, 8)]
  | 31 => [(true, out, 8)]
  | 35 | 37 => [(false, stack, 8)]
  | _ => []

def callData (s : Cpu) : List Access :=
  let j := descriptor s
  (setupSites j).flatMap (fixedData s.regs.rdi s.regs.rcx s.regs.rsp) ++
    if j.toJob.Valid then
      loopData (s.regs.rsi + j.leftOffset) (s.regs.rdx + j.rightOffset) 0 j.count.toNat ++
        [(true, s.regs.rcx, 8), (false, s.regs.rsp, 8)]
    else [(false, s.regs.rsp, 8)]

def Saves (s t : Cpu) : Prop :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
  t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
  t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
  t.regs.rdi = s.regs.rdi ∧ t.regs.rcx = s.regs.rcx

def clearedFlags (f : Flags) : Prop := f.cf = false ∧ f.pf = true ∧
  f.zf = true ∧ f.sf = false ∧ f.of = false

end Libp2p.ByteEquality.X86_64
