import Models.DecayX86_64
import Reference.Decay

namespace Libp2p.Decay.X86_64

open X86

def counter (s : Cpu) : Word := s.mem.readSize .q s.regs.rdi
def factor (s : Cpu) : Word := s.mem.readSize .q s.regs.rsi
def threshold (s : Cpu) : Word := s.mem.readSize .q s.regs.rdx
def output (s : Cpu) : Word := update (x86Product (counter s) (factor s)) (threshold s)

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

inductive ObservedStep (base : Val) : Cpu → Cpu → Event → Prop
  | exec {s : Cpu} {i : Instr} (running : s.ms = none) (fetched : fetch base s = some i) :
      ObservedStep base s (step i s) (observe s i)

inductive Retires (base : Val) : List Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Retires base [] s s
  | next {event trace initial after final} : ObservedStep base initial after event →
      Retires base trace after final → Retires base (event :: trace) initial final

end Libp2p.Decay.X86_64
