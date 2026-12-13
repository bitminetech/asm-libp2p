import Models.GsProposalX86_64
import Models.VarintLengthX86_64Trace
import Models.YamuxHeaderX86_64Trace
import Reference.GsProposal

namespace Libp2p.GsProposal.X86_64

open X86

def config (s : Cpu) : Val := s.regs.rdi
def input (s : Cpu) : Val := s.regs.rsi
def output (s : Cpu) : Val := s.regs.rdx
def v12 (s : Cpu) : Word := s.mem.readSize .q (config s + 640)
def v13 (s : Cpu) : Word := s.mem.readSize .q (config s + 688)
def index (s : Cpu) : Word := s.mem.readSize .q (input s)
def chosen (s : Cpu) : Version := select (v12 s) (v13 s) (index s)
def result (s : Cpu) : Word × Word := proposal (chosen s)

def literal (base : Val) (v : Version) : Val :=
  base + BitVec.ofNat 64 literalOffset + BitVec.ofNat 64 (16 * row v)

def codeAndTable : Nat := 104

def HasLiterals (base : Val) (m : Mem) : Prop :=
  ∀ v, m.readSize .q (literal base v) = (proposal v).1 ∧
    m.readSize .q (literal base v + 8) = (proposal v).2

def referenceMemory (s : Cpu) : Mem :=
  (s.mem.writeSize .q (output s) (result s).1).writeSize .q (output s + 8) (result s).2

def InBytes (a base : Val) (width : Nat) : Prop :=
  ∃ i : Fin width, a = base + BitVec.ofNat 64 i.val

def Protected (base : Val) (s : Cpu) (a : Val) : Prop :=
  InBytes a base codeAndTable ∨ InBytes a (config s) configExtent ∨ InBytes a (input s) 8 ∨
    InBytes a (output s) outputBytes ∨ InBytes a s.regs.rsp 8

structure Entry (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  literals : HasLiterals base s.mem
  running : s.ms = none
  pc : s.rip = base
  codeExtent : base.toNat + codeAndTable ≤ 2 ^ 64
  baseAligned : base.toNat % 8 = 0
  inputs : Valid (v12 s) (v13 s)
  configExtent : (config s).toNat + GsProposal.configExtent ≤ 2 ^ 64
  inputExtent : (input s).toNat + 8 ≤ 2 ^ 64
  outputExtent : (output s).toNat + outputBytes ≤ 2 ^ 64
  aligned : (config s).toNat % 8 = 0 ∧ (input s).toNat % 8 = 0 ∧ (output s).toNat % 8 = 0
  configCanonical : ∀ i : Fin GsProposal.configExtent, canonical (config s + BitVec.ofNat 64 i.val) = true
  inputCanonical : ∀ i : Fin 8, canonical (input s + BitVec.ofNat 64 i.val) = true
  outputCanonical : ∀ i : Fin outputBytes, canonical (output s + BitVec.ofNat 64 i.val) = true
  literalCanonical : ∀ i : Fin codeAndTable, canonical (base + BitVec.ofNat 64 i.val) = true
  outputOwned : ∀ i : Fin outputBytes,
    let a := output s + BitVec.ofNat 64 i.val
    ¬ InBytes a base codeAndTable ∧ ¬ InBytes a (config s) GsProposal.configExtent ∧
    ¬ InBytes a (input s) 8 ∧ ¬ InBytes a s.regs.rsp 8
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackExtent : s.regs.rsp.toNat + 8 < 2 ^ 64
  stackCanonical : ∀ i : Fin 8, canonical (s.regs.rsp + BitVec.ofNat 64 i.val) = true
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ off ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def path : List Nat := List.range 13

def eventAt (base : Val) (s : Cpu) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 0 => [(false, config s + 640, 8)]
    | 1 => [(false, config s + 688, 8)]
    | 3 => [(false, input s, 8)]
    | 7 => [(false, literal base (chosen s), 8)]
    | 8 => [(false, literal base (chosen s) + 8, 8)]
    | 9 => [(true, output s, 8)]
    | 10 => [(true, output s + 8, 8)]
    | 12 => [(false, s.regs.rsp, 8)]
    | _ => [])

def observation (s : Cpu) (inst : Instr) : Event :=
  (s.rip, match inst.op with
    | .bin .add size _ src | .bin .sub size _ src =>
      YamuxHeader.X86_64.operandAccess false size s (s.rip + BitVec.ofNat 64 inst.len) src
    | _ => YamuxHeader.X86_64.candidateDataAccess inst s)

def callTrace (base : Val) (s : Cpu) : List Event := path.map (eventAt base s)

inductive Runs (base : Val) : Nat → Cpu → Cpu → Prop
  | refl (s : Cpu) : Runs base 0 s s
  | step {s final : Cpu} {i : Instr} {n : Nat} :
    s.ms = none → fetch base s = some i → Runs base n (step i s) final →
    Runs base (n + 1) s final

inductive ObservedStep (base : Val) : Cpu → Cpu → Event → Prop
  | exec {s : Cpu} (site : Fin instructions.length) (running : s.ms = none)
      (fetched : fetch base s = some instructions[site.val]) :
      ObservedStep base s (step instructions[site.val] s) (observation s instructions[site.val])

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

end Libp2p.GsProposal.X86_64
