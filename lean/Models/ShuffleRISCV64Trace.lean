import Models.ShuffleRISCV64
import Models.ShuffleGeometry
import Requirements.RandomBelowRISCV64Equal

noncomputable section
namespace Libp2p.Shuffle.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

def site (d : Relocation) (i : Nat) : Site :=
  ((sites d)[i]?).getD ⟨0,.compressed 0,.C_JR (.Regidx 1),.C_JR (.Regidx 1)⟩

def operation (d : Relocation) : Nat → Op
  | 0 => .addi 2 2 (-48)
  | 1 => .store .double 1 2 40
  | 2 => .load .double 5 11 0
  | 3 => .load .double 6 11 8
  | 4 => .slli 5 5 2
  | 5 => .add 5 5 10
  | 6 => .store .double 12 2 8
  | 7 => .store .double 5 2 16
  | 8 => .addi 7 0 1
  | 9 => .branch .geu 7 6 52
  | 10 => .store .double 6 2 0
  | 11 => .addi 6 6 (-1)
  | 12 => .store .double 6 2 24
  | 13 => .load .double 10 2 8
  | 14 => .add 11 0 2
  | 15 => .jump ((jumpOffset d).signExtend 64)
  | 16 => .load .double 5 2 0
  | 17 => .load .double 7 2 16
  | 18 => .load .double 6 2 24
  | 19 => .slli 5 5 2
  | 20 => .add 5 5 7
  | 21 => .slli 28 6 2
  | 22 => .add 28 28 7
  | 23 => .load .word 29 5 0
  | 24 => .load .word 30 28 0
  | 25 => .store .word 30 5 0
  | 26 => .store .word 29 28 0
  | 27 => .jump (-52)
  | 28 => .addi 10 0 0
  | 29 => .load .double 1 2 40
  | 30 => .addi 2 2 48
  | _ => .ret

def instructionAt (d : Relocation) (i : Nat) : Instruction :=
  ⟨operation d i,(site d i).encoding.width⟩

def retire (d : Relocation) (i : Nat) (s : CPU) : CPU :=
  if i = 15 then
    {s.put 1 (s.pc+4) with pc := s.pc + (jumpOffset d).signExtend 64}
  else (instructionAt d i).step s

def touches (q : Plan) (i : Nat) : List Access :=
  match i with
  | 1 => [.write (q.sp+40) .double]
  | 2 => [.read q.rangePtr .double]
  | 3 => [.read (q.rangePtr+8) .double]
  | 6 => [.write (q.sp+8) .double]
  | 7 => [.write (q.sp+16) .double]
  | 10 => [.write q.sp .double]
  | 12 => [.write (q.sp+24) .double]
  | 13 => [.read (q.sp+8) .double]
  | 16 => [.read q.sp .double]
  | 17 => [.read (q.sp+16) .double]
  | 18 => [.read (q.sp+24) .double]
  | 23 => [.read q.selected .word]
  | 24 => [.read q.last .word]
  | 25 => [.write q.selected .word]
  | 26 => [.write q.last .word]
  | 29 => [.read (q.sp+40) .double]
  | _ => []

structure Fetched (b : Addr) (d : Relocation) (q : Plan) (i : Nat) (s : CPU)
    (m out : Machine) : Prop where
  inside : i < 32
  pc : s.pc = b + word (site d i).offset
  placed : ExactFetchPlacement s.mem s.pc
  bits : instructionBits s.mem s.pc = (site d i).encoding.fetchResult
  decode : decodeFetched m (instructionBits s.mem s.pc) =
    some ((site d i).encoding.width,.ok (site d i).instr m)
  observed : (operation d i).accesses s = touches q i
  data : ∀ a ∈ touches q i, DataPlacement a ∧ a.permitted s.mem = true
  step : stepScalar.run m = .ok (some (site d i).instr) out
  agrees : StateAgrees out (retire d i s)
  system : SystemRegistersAgree m out

inductive Segment (base : Addr) (d : Relocation) (q : Plan) (first : Nat) (s : CPU)
    (m : Machine) : Nat → CPU → Machine → Prop where
  | start : Segment base d q first s m first s m
  | snoc {i : Nat} {t : CPU} {n out : Machine} :
      Segment base d q first s m i t n → Fetched base d q i t n out →
      Segment base d q first s m (i+1) (retire d i t) out


def preserved (s t : CPU) : Prop :=
  savedRegisters t = savedRegisters s ∧ ∀ r ∈ [3,4,24,25,26,27], t.reg r = s.reg r



end Libp2p.Shuffle.RISCV64
