import Models.RandomBelowRISCV64
import Models.RandomBelowGeometry
import Requirements.RandomBlockRISCV64Equal

noncomputable section
namespace Libp2p.RandomBelow.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

def site (d : Relocation) (i : Nat) : Site :=
  ((sites d)[i]?).getD ⟨0,.compressed 0,.C_JR (.Regidx 1),.C_JR (.Regidx 1)⟩

/-- Register-only SLTU and SUB and the linking JAL retire directly through
    Sail. The remaining sites use the SHA scalar projection. -/
def operation (d : Relocation) : Nat → Op
  | 0 => .addi 2 2 (-48)
  | 1 => .store .double 1 2 40
  | 2 => .store .double 11 2 32
  | 3 => .add 11 0 2
  | 4 => .jump ((jumpOffset d).signExtend 64)
  | 5 => .load .double 11 2 32
  | 6 => .load .double 5 2 0
  | 7 => .load .double 6 11 0
  | 8 => .addi 7 0 0
  | 9 => .addi 28 0 64
  | 10 => .srli 29 5 63
  | 11 => .add 5 5 5
  | 12 => .add 7 7 7
  | 13 => .add 7 7 29
  | 15 => .addi 29 29 (-1)
  | 16 => .and 29 29 6
  | 18 => .addi 28 28 (-1)
  | 19 => .branch .ne 28 0 (-26)
  | 20 => .store .double 7 11 0
  | 21 => .load .double 1 2 40
  | 22 => .addi 2 2 48
  | _ => .ret

def instructionAt (d : Relocation) (i : Nat) : Instruction :=
  ⟨operation d i,(site d i).encoding.width⟩

def retire (d : Relocation) (i : Nat) (s : CPU) : CPU :=
  if i = 4 then
    {s.put 1 (s.pc+4) with pc := s.pc + (jumpOffset d).signExtend 64}
  else if i = 14 then
    (s.advance 4).put 29 (if (s.reg 7).toNat < (s.reg 6).toNat then 1 else 0)
  else if i = 17 then (s.advance 4).put 7 (s.reg 7 - s.reg 29)
  else (instructionAt d i).step s

def accesses (d : Relocation) (i : Nat) (s : CPU) : List Access :=
  if i = 14 ∨ i = 17 then [] else (operation d i).accesses s

def touches (q : Layout) (i : Nat) : List Access :=
  match i with
  | 1 => [.write (q.pack+40) .double]
  | 2 => [.write (q.pack+32) .double]
  | 5 => [.read (q.pack+32) .double]
  | 6 => [.read q.pack .double]
  | 7 => [.read q.slot .double]
  | 20 => [.write q.slot .double]
  | 21 => [.read (q.pack+40) .double]
  | _ => []

structure Fetched (b : Addr) (d : Relocation) (q : Layout) (i : Nat) (s : CPU)
    (m out : Machine) : Prop where
  inside : i < 24
  pc : s.pc = b + word (site d i).offset
  placed : ExactFetchPlacement s.mem s.pc
  bits : instructionBits s.mem s.pc = (site d i).encoding.fetchResult
  decode : decodeFetched m (instructionBits s.mem s.pc) =
    some ((site d i).encoding.width,.ok (site d i).instr m)
  observed : accesses d i s = touches q i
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


inductive Rounds (b : Word) (d : Relocation) (q : Layout) (s : CPU) (m : Machine) :
    Nat → CPU → Machine → Prop where
  | start : Rounds b d q s m 0 s m
  | next {k : Nat} {u v : CPU} {a c : Machine} :
      Rounds b d q s m k u a → Segment b d q 10 u a 20 v c →
      Rounds b d q s m (k+1) v c

end Libp2p.RandomBelow.RISCV64
