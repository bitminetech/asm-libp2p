import Models.CopyX86_64Access

namespace Libp2p.Copy.X86_64

open X86
open Libp2p.VarintPut.X86_64 (Observation observe)

def wordBody : List Site := [34, 35, 36, 37, 38, 39]

def byteBody : List Site := [42, 43, 44, 45, 46, 47]

def comparison (cc : Cc) (lhs rhs : Val) : Bool :=
  Cc.eval cc { (default : Flags) with cf := decide (lhs.toNat < rhs.toNat), zf := lhs == rhs }

def Separated (base address : Val) (size : Nat) : Prop :=
  ∀ i < image.length, ∀ j < size,
    base + BitVec.ofNat 64 i ≠ address + BitVec.ofNat 64 j

def passWidth (wide : Bool) : Nat := if wide then 8 else 1

def passSites (wide : Bool) : List Site := if wide then [32, 33] ++ wordBody else [40, 41] ++ byteBody

def payloadSites (count : Nat) : List Site :=
  (List.replicate (count / 8) (passSites true)).flatten ++ [32, 33] ++
    (List.replicate (count % 8) (passSites false)).flatten ++ [40, 41]

/-- Fetched x86 transitions with an explicit stop test before each step. -/
inductive BeforeReturn (base stop : Val) : Nat → Cpu → Cpu → Prop where
  | done (s : Cpu) : BeforeReturn base stop 0 s s
  | next {site s t final n} : s.rip ≠ stop → StepAt base site s t →
      BeforeReturn base stop n t final → BeforeReturn base stop (n + 1) s final

def readJob (s : Cpu) : WordJob :=
  let word (offset : Val) := s.mem.readSize .q (s.regs.rdi + offset)
  ⟨word 0, word 8, word 16, word 24, word 32, word 40⟩

def destinationSites (j : WordJob) : List Site :=
  [0, 1, 2] ++ if comparison .b j.stateExtent j.destinationOffset then [3, 4] else [3, 4, 5, 6, 7]

def sourceSites (r : Regs) : List Site :=
  (if comparison .b r.rax r.r9 then [25, 26] else [25, 26, 27, 28, 29]) ++
    if machineRoom r.r9 r.r10 r.rax then [30, 31] else []

def modeSites (r : Regs) : List Site :=
  if r.rcx = 0#64 then [11, 12]
  else if r.rcx ≠ 1#64 then [11, 12, 13, 14] else [11, 12, 13, 14, 15, 16]

def overlapSites (r : Regs) : List Site :=
  if comparison .be r.r11 r.r9 then [17, 18] else [17, 18, 19, 20, 21, 22]

abbrev badMode (r : Regs) : Prop :=
  r.rcx ≠ 1#64 ∨ r.rax ≠ 0#64

def selectionSites (r : Regs) : List Site :=
  modeSites r ++
    if r.rcx = 0#64 ∨ badMode r then []
    else overlapSites r ++
      if machineForwardSafe r.r9 r.r11 r.r10 then [23, 24] else []

def callPlan (s : Cpu) : Nat × Option (Word × Word × Word) :=
  wordPlan (readJob s) s.regs.rsi s.regs.rdx

def selectionRegs (j : WordJob) : Regs :=
  { (default : Regs) with
    rcx := j.mode
    rax := j.sourceExtent
    r9 := j.sourceOffset
    r11 := j.destinationOffset
    r10 := j.count }

def sourceRegs (j : WordJob) : Regs :=
  { (selectionRegs j) with rax := if j.mode = 0#64 then j.sourceExtent else j.stateExtent }

def validationSites (j : WordJob) : List Site :=
  destinationSites j ++
    if machineRoom j.destinationOffset j.count j.stateExtent then
      [8, 9, 10] ++ selectionSites (selectionRegs j) ++
        (if j.mode = 0#64 ∨ ((j.mode = 1#64 ∧ j.sourceExtent = 0#64) ∧
            machineForwardSafe j.sourceOffset j.destinationOffset j.count = true)
          then sourceSites (sourceRegs j) else [])
    else []

def returnAddress (s : Cpu) : Val :=
  s.mem.readSize .q s.regs.rsp

def outcomeSites (plan : Nat × Option (Word × Word × Word)) : List Site :=
  match plan.2 with
  | none => if plan.1 = 1 then [50, 51] else [52, 53]
  | some (_, _, count) => payloadSites count.toNat ++ [48, 49]

def callSites (s : Cpu) : List Site :=
  validationSites (readJob s) ++ outcomeSites (callPlan s)

def returnAccess (stack : Val) : List Access :=
  [quiet, (some (stack, 8), none)]

def outcomeAccess (stack : Val) (plan : Nat × Option (Word × Word × Word)) : List Access :=
  (match plan.2 with
   | none => []
   | some (src, dst, count) => payloadAccess src dst count) ++ returnAccess stack

def callAccess (s : Cpu) : List Access :=
  (validationSites (readJob s)).map (descriptorAccess s.regs.rdi) ++
    outcomeAccess s.regs.rsp (callPlan s)

def ABIFrame (s t : Cpu) : Prop :=
  t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
  t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧
  t.regs.r15 = s.regs.r15 ∧ t.regs.rdi = s.regs.rdi

def byteView (m : Mem) : Copy.Memory :=
  fun a => UInt8.ofBitVec (m.read (BitVec.ofNat 64 a))

def Shadow (m : Mem) (pure : Copy.Memory) : Prop :=
  ∀ a < 2^64, byteView m a = pure a

def expected (s : Cpu) : Nat × Copy.Memory :=
  runJob (byteView s.mem) (readJob s).toJob s.regs.rsi.toNat s.regs.rdx.toNat

abbrev Peer := Val × BitVec 8

def Spares (w : Peer) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p, n) → ∀ i < n, p + BitVec.ofNat 64 i ≠ w.1) ∧
  (∀ p n, o.write = some (p, n) → ∀ i < n, w.1 ≠ p + BitVec.ofNat 64 i)

def SparesImage (base : Val) (w : Peer) : Prop :=
  ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1

inductive Observed (base stop : Val) : List Site → List Observation → Cpu → Cpu → Prop where
  | done (s : Cpu) : s.rip = stop → Observed base stop [] [] s s
  | next {i s t tail events} :
      s.rip = sitePC base i → s.ms = none → s.rip ≠ stop →
      fetch base s = some instructions[i.val]! →
      Observed base stop tail events (step instructions[i.val]! s) t →
      Observed base stop (i :: tail) (observe s instructions[i.val]! :: events) s t

def applyPeers (s : Cpu) (writes : List Peer) : Cpu :=
  writes.foldl (fun state w => {state with mem := state.mem.write w.1 w.2}) s

inductive Scheduled (base stop : Val) : List (List Peer) → List Site → List Observation → Cpu → Cpu → Prop where
  | done (s : Cpu) (last : List Peer) : s.rip = stop →
      Scheduled base stop [last] [] [] s (applyPeers s last)
  | next {s u t : Cpu} {first : List Peer} {later : List (List Peer)} {i : Site}
      {tail : List Site} {events : List Observation} :
      u = applyPeers s first →
      u.rip = sitePC base i → u.ms = none → u.rip ≠ stop →
      fetch base u = some instructions[i.val]! →
      Scheduled base stop later tail events (step instructions[i.val]! u) t →
      Scheduled base stop (first :: later) (i :: tail) (observe u instructions[i.val]! :: events) s t

def Region (base : Val) (size : Nat) (a : Val) : Prop :=
  ∃ i < size, a = base + BitVec.ofNat 64 i

def AccessWithin (read write : Val → Prop) (access : Access) : Prop :=
  (∀ p n, access.1 = some (p, n) → ∀ i < n, read (p + BitVec.ofNat 64 i)) ∧
  (∀ p n, access.2 = some (p, n) → ∀ i < n, write (p + BitVec.ofNat 64 i))

end Libp2p.Copy.X86_64
