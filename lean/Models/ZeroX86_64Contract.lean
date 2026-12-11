import Models.ZeroX86_64Trace

namespace Libp2p.Zero.X86_64

open X86

def Separated (base address : Val) (size : Nat) : Prop :=
  ∀ i < image.length, ∀ j < size,
    base + BitVec.ofNat 64 i ≠ address + BitVec.ofNat 64 j

def width (wide : Bool) : Nat := if wide then 8 else 1

def loopSite (wide : Bool) : Site := if wide then 12 else 18

def exitTarget (wide : Bool) : Site := if wide then 18 else 24

def iteration (wide : Bool) : List Site :=
  if wide then [12, 13, 14, 15, 16, 17] else [18, 19, 20, 21, 22, 23]

def storeZero (wide : Bool) (m : Mem) (dst : Val) : Mem :=
  if wide then m.writeSize .q dst 0#64 else m.write dst 0#8

def storeMany (wide : Bool) : Nat → Mem → Val → Mem
  | 0, m, _ => m
  | n + 1, m, dst => storeMany wide n (storeZero wide m dst) (dst + BitVec.ofNat 64 (width wide))

def CanStore (wide : Bool) (base dst : Val) (n : Nat) : Prop :=
  ∀ i, i < n → Separated base (dst + BitVec.ofNat 64 (width wide * i)) (width wide)

def descriptor (s : Cpu) : WordJob :=
  ⟨s.mem.readSize .q s.regs.rdi, s.mem.readSize .q (s.regs.rdi + 8#64),
    s.mem.readSize .q (s.regs.rdi + 16#64)⟩

def validationSites (j : WordJob) : List Site :=
  [0, 1, 2, 3] ++ if j.extent.toNat < j.offset.toNat then [] else [4, 5, 6, 7]

def validationData (j : WordJob) (p : Val) : List Access :=
  [(false, p, 8), (false, p + 8#64, 8)] ++
    if j.extent.toNat < j.offset.toNat then [] else [(false, p + 16#64, 8)]

inductive BeforeReturn (base stop : Val) : Nat → Cpu → Cpu → Prop where
  | done (s : Cpu) : BeforeReturn base stop 0 s s
  | next {site s t final n} : s.rip ≠ stop → StepAt base site s t →
      BeforeReturn base stop n t final → BeforeReturn base stop (n + 1) s final

def loopSites (wide : Bool) (count : Nat) : List Site :=
  let words := if wide then count / 8 else 0
  (List.replicate words (iteration true)).flatten ++
    (if wide then [12, 13] else []) ++
    (List.replicate (count - words * 8) (iteration false)).flatten ++ [18, 19]

def loopData (wide : Bool) (count : Nat) (dst : Val) : List Access :=
  let words := if wide then count / 8 else 0
  ((List.range words).map fun i => (true, dst + BitVec.ofNat 64 (8 * i), 8)) ++
    ((List.range (count - words * 8)).map fun i =>
      (true, (dst + BitVec.ofNat 64 (8 * words)) + BitVec.ofNat 64 i, 1))

def payload (m : Mem) (dst : Val) (n words : Nat) : Mem :=
  storeMany false (n - words * 8) (storeMany true words m dst)
    (dst + BitVec.ofNat 64 (8 * words))

def readySites (j : WordJob) : List Site :=
  [8, 9, 10, 11] ++ loopSites (decide (j.offset &&& 7#64 = 0#64)) j.count.toNat ++ [24]

def callSites (j : WordJob) : List Site :=
  validationSites j ++ (if valid j then readySites j else [25, 26])

def returnAddress (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

def destination (s : Cpu) : Val := s.regs.rsi + (descriptor s).offset

def outputMemory (s : Cpu) : Mem :=
  let j := descriptor s
  if valid j then payload s.mem (destination s) j.count.toNat
    (if j.offset &&& 7#64 = 0#64 then j.count.toNat / 8 else 0)
  else s.mem

def callData (j : WordJob) (job dst stack : Val) : List Access :=
  validationData j job ++
    (if valid j then loopData (decide (j.offset &&& 7#64 = 0#64)) j.count.toNat dst else []) ++
    [(false, stack, 8)]

def Shadow (m : Mem) (plain : Zero.Memory) : Prop :=
  ∀ a, a < 2^64 → UInt8.ofBitVec (m.read (BitVec.ofNat 64 a)) = plain a

def Saves (s t : Cpu) : Prop :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
  t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧
  t.regs.r15 = s.regs.r15 ∧ t.regs.rdi = s.regs.rdi

end Libp2p.Zero.X86_64
