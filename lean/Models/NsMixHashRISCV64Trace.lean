import Models.NsMixHashRISCV64Entry
import Models.NsMixHashBounds

noncomputable section
namespace Libp2p.NsMixHash.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

def site (d : Relocation) (i : Nat) : Site :=
  ((sites d)[i]?).getD ⟨0,.compressed 0,.C_JR (.Regidx 1),.C_JR (.Regidx 1)⟩

def operation (d : Relocation) : Nat → Op
  | 0 => .addi 2 2 (-16)
  | 1 => .store .double 1 2 8
  | 2 => .load .double 5 11 0
  | 3 => .store .double 5 10 24
  | 4 => .load .double 5 11 8
  | 5 => .store .double 5 10 32
  | 6 => .load .double 5 11 16
  | 7 => .store .double 5 10 40
  | 8 => .load .double 5 11 24
  | 9 => .store .double 5 10 48
  | 10 => .jump ((jumpOffset d).signExtend 64)
  | 11 => .load .double 1 2 8
  | 12 => .addi 2 2 16
  | _ => .ret

def instructionAt (d : Relocation) (i : Nat) : Instruction :=
  ⟨operation d i,(site d i).encoding.width⟩

/-- The relocated JAL additionally writes the return address. -/
def retire (d : Relocation) (i : Nat) (s : CPU) : CPU :=
  if i = 10 then
    {s.put 1 (s.pc+4) with pc := s.pc + (jumpOffset d).signExtend 64}
  else (instructionAt d i).step s

def touches (q : Layout) (i : Nat) : List Access :=
  match i with
  | 1 => [.write (q.pack+8) .double]
  | 11 => [.read (q.pack+8) .double]
  | 0 | 10 | 12 | 13 => []
  | _ => if i % 2 = 1 then [.write (q.transcript+word (24+8*((i-3)/2))) .double]
         else [.read (q.key+word (8*((i-2)/2))) .double]

structure Fetched (b : Addr) (d : Relocation) (q : Layout) (i : Nat) (s : CPU)
    (m out : Machine) : Prop where
  inside : i < 14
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

inductive Segment (base : Addr) (d : Relocation) (q : Layout) (first : Nat) (s : CPU)
    (m : Machine) : Nat → CPU → Machine → Prop where
  | start : Segment base d q first s m first s m
  | snoc {i : Nat} {t : CPU} {n out : Machine} :
      Segment base d q first s m i t n → Fetched base d q i t n out →
      Segment base d q first s m (i+1) (retire d i t) out


def preserved (s t : CPU) : Prop :=
  savedRegisters t = savedRegisters s ∧ ∀ r ∈ [3,4,24,25,26,27], t.reg r = s.reg r


end Libp2p.NsMixHash.RISCV64
