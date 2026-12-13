import Models.NoiseOutX86_64
import Models.VarintLengthX86_64Trace
import Models.YamuxHeaderX86_64Trace
import Reference.NoiseOut

namespace Libp2p.NoiseOut.X86_64
open X86

def used (s : Cpu) : Val := s.mem.readSize .q (s.regs.rdi + 152)
def wanted (s : Cpu) : Val := s.mem.readSize .q s.regs.rsi
def raw (s : Cpu) : Val := s.mem.readSize .q (s.regs.rdi + 1624)
def flags (s : Cpu) : Val := s.mem.readSize .q (s.regs.rdi + 8)
def transport (s : Cpu) : Bool := (flags s &&& 64) != 0
def lengths (s : Cpu) : Lengths := ⟨(used s).toNat, (raw s).toNat⟩
def fits (s : Cpu) : Bool := decide ((wanted s).toNat ≤ capacity - (used s).toNat)

def result (s : Cpu) : Reservation :=
  reserve (lengths s) (transport s) (wanted s).toNat

def expectedStatus (s : Cpu) : Val :=
  match result s with
  | .full => 1
  | .reserved .. => 0

def expectedMemory (s : Cpu) : Mem :=
  match result s with
  | .full => s.mem
  | .reserved offset next =>
    let m := s.mem.writeSize .q (s.regs.rdi + 152) (BitVec.ofNat 64 next.used)
    let m := if transport s then m else m.writeSize .q (s.regs.rdi + 1624) (BitVec.ofNat 64 next.raw)
    m.writeSize .q s.regs.rdx (BitVec.ofNat 64 offset)

def InBytes (address start : Val) (length : Nat) : Prop :=
  ∃ i : Fin length, address = start + BitVec.ofNat 64 i.val

def Protected (base : Val) (s : Cpu) (a : Val) : Prop :=
  InBytes a base image.length ∨ InBytes a s.regs.rdi connectionExtent ∨
  InBytes a s.regs.rsi 8 ∨ InBytes a s.regs.rdx 8 ∨ InBytes a s.regs.rsp 8

structure Entry (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  capBranchCanonical : canonical (base + 56) = true
  transportBranchCanonical : canonical (base + 50) = true
  valid : Valid (lengths s)
  running : s.ms = none
  pc : s.rip = base
  codeExtent : base.toNat + image.length ≤ 2 ^ 64
  connAligned : s.regs.rdi.toNat % 8 = 0
  inputAligned : s.regs.rsi.toNat % 8 = 0
  outputAligned : s.regs.rdx.toNat % 8 = 0
  connExtent : s.regs.rdi.toNat + connectionExtent ≤ 2 ^ 64
  inputExtent : s.regs.rsi.toNat + 8 ≤ 2 ^ 64
  outputExtent : s.regs.rdx.toNat + 8 ≤ 2 ^ 64
  connCanonical : ∀ i : Fin connectionExtent, canonical (s.regs.rdi + BitVec.ofNat 64 i.val) = true
  inputCanonical : ∀ i : Fin 8, canonical (s.regs.rsi + BitVec.ofNat 64 i.val) = true
  outputCanonical : ∀ i : Fin 8, canonical (s.regs.rdx + BitVec.ofNat 64 i.val) = true
  connOwned : ∀ i : Fin connectionExtent,
    let a := s.regs.rdi + BitVec.ofNat 64 i.val
    ¬ InBytes a base image.length ∧ ¬ InBytes a s.regs.rsi 8 ∧
      ¬ InBytes a s.regs.rdx 8 ∧ ¬ InBytes a s.regs.rsp 8
  outputOwned : ∀ i : Fin 8,
    let a := s.regs.rdx + BitVec.ofNat 64 i.val
    ¬ InBytes a base image.length ∧ ¬ InBytes a s.regs.rsi 8 ∧ ¬ InBytes a s.regs.rsp 8
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackExtent : s.regs.rsp.toNat + 8 < 2 ^ 64
  stackCanonical : ∀ i : Fin 8, canonical (s.regs.rsp + BitVec.ofNat 64 i.val) = true
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ off ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off

def path (s : Cpu) : List Nat :=
  [0, 1, 2, 3, 4, 5] ++
    if fits s then [6, 7, 8, 9] ++ (if transport s then [] else [10]) ++ [11, 12, 13]
    else [14, 15]

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def eventAt (base : Val) (s : Cpu) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 0 => [(false, s.regs.rdi + 152, 8)]
    | 1 => [(false, s.regs.rsi, 8)]
    | 7 => [(true, s.regs.rdi + 152, 8)]
    | 8 => [(false, s.regs.rdi + 8, 8)]
    | 10 => [(true, s.regs.rdi + 1624, 8)]
    | 11 => [(true, s.regs.rdx, 8)]
    | 13 | 15 => [(false, s.regs.rsp, 8)]
    | _ => [])

def observation (s : Cpu) (inst : Instr) : Event :=
  (s.rip, match inst.op with
    | .bin .cmp size dst _ | .bin .test size dst _ =>
      YamuxHeader.X86_64.operandAccess false size s (s.rip + BitVec.ofNat 64 inst.len) dst
    | _ => YamuxHeader.X86_64.candidateDataAccess inst s)

def callTrace (base : Val) (s : Cpu) : List Event :=
  (path s).map (eventAt base s)

inductive Runs (base : Val) : Nat → Cpu → Cpu → Prop
  | refl (s : Cpu) : Runs base 0 s s
  | step {s final : Cpu} {i : Instr} {n : Nat} :
    s.ms = none → fetch base s = some i → Runs base n (step i s) final →
    Runs base (n + 1) s final

inductive ObservedStep (base : Val) : Cpu → Cpu → Event → Prop
  | exec {s : Cpu} (index : Fin (instructions).length) (running : s.ms = none)
      (fetched : fetch base s = some (instructions)[index.val]) :
      ObservedStep base s (step (instructions)[index.val] s) (observation s (instructions)[index.val])

inductive Retires (base : Val) : List Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Retires base [] s s
  | next {event trace s t final} : ObservedStep base s t event →
      Retires base trace t final → Retires base (event :: trace) s final

inductive Interleaves (base : Val) : List Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Interleaves base [] s s
  | cpu {event trace s t final} : ObservedStep base s t event →
      Interleaves base trace t final → Interleaves base (event :: trace) s final
  | peer {trace s final} (address : Val) (byte : BitVec 8) :
      Interleaves base trace {s with mem := s.mem.write address byte} final →
      Interleaves base trace s final

end Libp2p.NoiseOut.X86_64
