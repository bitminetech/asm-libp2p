import Models.YamuxHeaderX86_64Live
import Reference.YamuxHeader

namespace Libp2p.YamuxHeader.X86_64
open X86

/-- Retire instructions fetched from the current byte memory at each boundary. -/
inductive LiveRetires (base : Val) : Nat → Cpu → Cpu → Prop
  | zero (s : Cpu) : LiveRetires base 0 s s
  | next {n : Nat} {s t : Cpu} (inst : Instr) :
      LiveRetires base n s t → t.ms = none → liveFetch base t = some inst →
      LiveRetires base (n + 1) s (step inst t)

/-- Data accesses extracted from the candidate instruction operands. The
underlying x86 model has total memory and does not provide a native trace. -/
def operandAccess (write : Bool) (size : Size) (s : Cpu) (nextRip : Val) : Operand → List (Bool × Val × Nat)
  | .mem ea => [(write, ea.addr s nextRip, size.bytes)]
  | _ => []

def candidateDataAccess (inst : Instr) (s : Cpu) : List (Bool × Val × Nat) :=
  match inst.op with
  | .mov size dst src => operandAccess false size s (s.rip + BitVec.ofNat 64 inst.len) src ++
      operandAccess true size s (s.rip + BitVec.ofNat 64 inst.len) dst
  | .ret => [(false, s.regs.rsp, 8)]
  | _ => []

def expectedDataAccess (s : Cpu) : Nat → List (Bool × Val × Nat)
  | 0 => [(false, s.regs.rdi, 8)]
  | 1 => [(false, s.regs.rsi, 8)]
  | 2 => [(false, s.regs.rdx, 8)]
  | 3 => [(false, s.regs.rcx, 8)]
  | 4 => [(true, s.regs.r8, 1)]
  | 5 => [(true, s.regs.r8 + 1, 1)]
  | 7 => [(true, s.regs.r8 + 2, 2)]
  | 9 => [(true, s.regs.r8 + 4, 4)]
  | 11 => [(true, s.regs.r8 + 8, 4)]
  | 13 => [(false, s.regs.rsp, 8)]
  | _ => []

/-- A decoded live prefix with its operand-derived data observations. -/
inductive IndexedRun (base : Val) (start : Cpu) : List (List (Bool × Val × Nat)) → Cpu → Prop
  | done : IndexedRun base start [] start
  | next {events : List (List (Bool × Val × Nat))} {s : Cpu} (site : Fin 14) :
      IndexedRun base start events s → s.ms = none → ImageLoaded base s.mem →
      s.rip = sitePC base site →
      IndexedRun base start (events ++ [candidateDataAccess (instructionAt site) s])
        (step (instructionAt site) s)

inductive Interleaves (base : Val) : Cpu → List (List (Bool × Val × Nat)) → Cpu → Prop
  | done (s : Cpu) : Interleaves base s [] s
  | cpu {s final : Cpu} {events : List (List (Bool × Val × Nat))} (site : Fin 14) :
      s.ms = none → ImageLoaded base s.mem → s.rip = sitePC base site →
      liveFetch base s = some (instructionAt site) →
      Interleaves base (step (instructionAt site) s) events final →
      Interleaves base s (candidateDataAccess (instructionAt site) s :: events) final
  | peer {s final : Cpu} {events : List (List (Bool × Val × Nat))} (a : Val) (b : BitVec 8) :
      Interleaves base {s with mem := s.mem.write a b} events final → Interleaves base s events final

def writeBytes (m : Mem) (p : BitVec 64) : List (BitVec 8) → Mem
  | [] => m
  | b :: rest => writeBytes (m.write p b) (p + 1) rest

def referenceMemory (s : Cpu) : Mem :=
  writeBytes s.mem s.regs.r8
    ((fromWords (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi))
      (UInt64.ofBitVec (s.mem.readSize .q s.regs.rsi))
      (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdx))
      (UInt64.ofBitVec (s.mem.readSize .q s.regs.rcx))).map UInt8.toBitVec)

/-- Architectural timing allowlist; physical latency remains a target assumption. -/
def timingAllowed (inst : Instr) : Bool :=
  match inst.op with
  | .mov _ _ _ | .rot _ _ _ _ | .bswap _ _ | .bin _ _ _ _ | .ret => true
  | _ => false

end Libp2p.YamuxHeader.X86_64
