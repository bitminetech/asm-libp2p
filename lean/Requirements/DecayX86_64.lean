import Models.DecayX86_64
import Reference.Decay

namespace Libp2p.Decay.X86_64

open X86 X86.SoftFloat

def counter (s : Cpu) : Word := s.mem.readSize .q s.regs.rdi
def factor (s : Cpu) : Word := s.mem.readSize .q s.regs.rsi
def threshold (s : Cpu) : Word := s.mem.readSize .q s.regs.rdx
def output (s : Cpu) : Word := update (x86Product (counter s) (factor s)) (threshold s)

def product (s : Cpu) : Word := x86Product (counter s) (factor s)
def multiplicationFlags (s : Cpu) : BitVec 32 := (fmul binary64 0 (counter s) (factor s)).2
def comparisonFlags (s : Cpu) : BitVec 32 := preFlags binary64 false (threshold s) (binary64.mag (product s))

def GprsKept (s t : Cpu) : Prop :=
  ∀ r : GPR, r ∉ [.rax, .rcx, .rsp] → t.regs.get r = s.regs.get r

def XmmKept (s t : Cpu) : Prop :=
  ∀ r : XmmReg, r ∉ [.x0, .x1, .x2, .x3] → t.getXmm r = s.getXmm r

def fpEnvironment (s : Cpu) : Prop := s.mxcsr &&& 0xffc0 = 0x1f80

structure Entry (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  storePcCanonical : X86.canonical (base + 49) = true
  floating : fpEnvironment s
  aligned : s.regs.rdi.toNat % 8 = 0 ∧ s.regs.rsi.toNat % 8 = 0 ∧ s.regs.rdx.toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  canonicalData : ∀ i : Fin 8,
    X86.canonical (s.regs.rdi + BitVec.ofNat 64 i.val) = true ∧
    X86.canonical (s.regs.rsi + BitVec.ofNat 64 i.val) = true ∧
    X86.canonical (s.regs.rdx + BitVec.ofNat 64 i.val) = true ∧
    X86.canonical (s.regs.rsp + BitVec.ofNat 64 i.val) = true
  counterSeparate : ∀ i j : Fin 8,
    s.regs.rdi + BitVec.ofNat 64 i.val ≠ s.regs.rsi + BitVec.ofNat 64 j.val ∧
    s.regs.rdi + BitVec.ofNat 64 i.val ≠ s.regs.rdx + BitVec.ofNat 64 j.val ∧
    s.regs.rdi + BitVec.ofNat 64 i.val ≠ s.regs.rsp + BitVec.ofNat 64 j.val
  codeSeparate : ∀ i : Fin 8, ∀ j : Fin image.length,
    s.regs.rdi + BitVec.ofNat 64 i.val ≠ base + BitVec.ofNat 64 j.val
  returnCanonical : X86.canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ off ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off

def path (s : Cpu) : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] ++
    (if below (x86Product (counter s) (factor s)) (threshold s) then [10] else []) ++
    [11, 12, 13]

abbrev Event := Val × Option (Bool × Val × Nat)

def eventAt (base : Val) (s : Cpu) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 0 => some (false, s.regs.rdi, 8)
    | 1 => some (false, s.regs.rsi, 8)
    | 3 => some (false, s.regs.rdx, 8)
    | 11 => some (true, s.regs.rdi, 8)
    | 13 => some (false, s.regs.rsp, 8)
    | _ => none)

def callTrace (base : Val) (s : Cpu) : List Event := (path s).map (eventAt base s)

def observe (s : Cpu) (i : Instr) : Event :=
  (s.rip, match i.op with
  | .vmovsld size _ ea => some (false, ea.addr s (s.rip + BitVec.ofNat 64 i.len), size.bytes)
  | .vmovsst size ea _ => some (true, ea.addr s (s.rip + BitVec.ofNat 64 i.len), size.bytes)
  | .ret => some (false, s.regs.rsp, 8)
  | _ => none)

structure StepConditions (i : Fin 14) (s : Cpu) : Prop where
  floating : i.val = 2 ∨ i.val = 8 → (s.mxcsr >>> (7 : Nat)) &&& 63 = 63
  branching : i.val = 9 → X86.canonical (s.rip + 2 + 4) = true
  returning : i.val = 13 → X86.canonical (s.mem.readSize .q s.regs.rsp) = true

inductive ObservedStep (base : Val) : Cpu → Cpu → Event → Prop
  | exec {s : Cpu} (i : Fin 14) (running : s.ms = none) (conditions : StepConditions i s)
      (fetched : fetch base s = some instructions[i.val]) :
      ObservedStep base s (step instructions[i.val] s) (observe s instructions[i.val])

inductive Retires (base : Val) : List Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Retires base [] s s
  | next {event trace initial after final} : ObservedStep base initial after event →
      Retires base trace after final → Retires base (event :: trace) initial final

inductive Interleaves (base : Val) : List Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Interleaves base [] s s
  | cpu {event trace initial after final} : ObservedStep base initial after event →
      Interleaves base trace after final → Interleaves base (event :: trace) initial final
  | peer {trace initial final} (address : Val) (byte : BitVec 8)
      (code : ∀ i : Fin image.length, base + BitVec.ofNat 64 i.val ≠ address)
      (data : ∀ event ∈ trace, ∀ write p n, event.2 = some (write, p, n) →
        ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ address) :
      Interleaves base trace {initial with mem := initial.mem.write address byte} final →
      Interleaves base trace initial final

end Libp2p.Decay.X86_64
