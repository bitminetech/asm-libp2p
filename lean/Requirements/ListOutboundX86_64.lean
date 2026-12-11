import Models.ListOutboundX86_64
import Models.YamuxHeaderX86_64Trace

namespace Libp2p.ListOutbound.X86_64
open X86

def indexWord (s : Cpu) : Val := s.mem.readSize .q s.regs.rsi
def listCell (s : Cpu) : Val := s.regs.rdi + indexWord s * 4
def peerNumber (s : Cpu) : Val := Value.writeView .d 0 (s.mem.readSize .d (listCell s))
def tableField (s : Cpu) : Val := s.regs.rdx + 1328
def tableStart (s : Cpu) : Val := s.mem.readSize .q (tableField s)
def tableCount (s : Cpu) : Nat := (s.mem.readSize .q (tableField s + 8)).toNat
def stateBytes (s : Cpu) : Nat := (s.mem.readSize .q s.regs.rdx).toNat
def flagsAddress (s : Cpu) : Val := s.regs.rdx + tableStart s + peerNumber s * 184 + 72
def resultWord (s : Cpu) : Val := outcome (outbound (s.mem.readSize .q (flagsAddress s)))
def resultMemory (s : Cpu) : Mem := s.mem.writeSize .q s.regs.rcx (resultWord s)
def Span (base : Val) (n : Nat) (a : Val) : Prop := ∃ i < n, a = base + BitVec.ofNat 64 i
def ReturnWord (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

structure Entry (base : Val) (count extent : Nat) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  layout : Layout count extent (stateBytes s) (tableStart s).toNat (tableCount s)
    (indexWord s).toNat (peerNumber s).toNat
  listSpan : s.regs.rdi.toNat + extent ≤ 2^64
  stateSpan : s.regs.rdx.toNat + stateBytes s ≤ 2^64
  indexSpan : s.regs.rsi.toNat + 8 ≤ 2^64
  outputSpan : s.regs.rcx.toNat + 8 ≤ 2^64
  aligned : ∀ r ∈ ([.rdi, .rsi, .rdx, .rcx] : List GPR), (s.regs.get r).toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  separate : ∀ p, Span s.regs.rcx 8 p → ¬ (Span s.regs.rdi extent p ∨
    Span s.regs.rsi 8 p ∨ Span s.regs.rdx (stateBytes s) p ∨
    Span base image.length p ∨ Span s.regs.rsp 8 p)
  canonical : ∀ (p : Val) (n : Nat), (p,n) ∈
    [(s.regs.rsi,8),(listCell s,4),(tableField s,8),(flagsAddress s,8),(s.regs.rcx,8),(s.regs.rsp,8)] →
    ∀ i : Fin n, X86.canonical (p + BitVec.ofNat 64 i.val) = true
  returnCanonical : X86.canonical (ReturnWord s) = true
  returnOutside : ∀ off ∈ offsets, ReturnWord s ≠ base + BitVec.ofNat 64 off

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def eventAt (base : Val) (s : Cpu) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 0 => [(false, s.regs.rsi, 8)]
    | 1 => [(false, listCell s, 4)]
    | 3 => [(false, tableField s, 8)]
    | 5 => [(false, flagsAddress s, 8)]
    | 7 => [(true, s.regs.rcx, 8)]
    | 9 => [(false, s.regs.rsp, 8)]
    | _ => [])

def observation (s : Cpu) (inst : Instr) : Event :=
  (s.rip, match inst.op with
    | .imulr size _ src _ | .bin .add size _ src =>
      YamuxHeader.X86_64.operandAccess false size s (s.rip + BitVec.ofNat 64 inst.len) src
    | _ => YamuxHeader.X86_64.candidateDataAccess inst s)

def callTrace (base : Val) (s : Cpu) : List Event :=
  (List.range 10).map (eventAt base s)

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

end Libp2p.ListOutbound.X86_64
