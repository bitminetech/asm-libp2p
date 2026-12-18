import Models.PeerIdProtoRISCV64Entry
import Models.PeerIdProtoBounds

noncomputable section
namespace Libp2p.PeerIdProto.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

def site (d : Relocation) (i : Nat) : Site :=
  ((sites d)[i]?).getD ⟨0,.compressed 0,.C_JR (.Regidx 1),.C_JR (.Regidx 1)⟩

def operation (d : Relocation) : Nat → Op
  | 0 => .addi 2 2 (-16)
  | 1 => .store .double 1 2 8
  | 2 => .load .double 5 10 16
  | 3 => .addi 6 0 42
  | 4 => .branch .ltu 6 5 68
  | 5 => .slli 5 5 56
  | 6 => .store .double 5 11 0
  | 7 => .load .double 5 10 24
  | 8 => .store .double 5 11 8
  | 9 => .load .double 5 10 32
  | 10 => .store .double 5 11 16
  | 11 => .load .double 5 10 40
  | 12 => .store .double 5 11 24
  | 13 => .load .double 5 10 48
  | 14 => .store .double 5 11 32
  | 15 => .load .double 5 10 56
  | 16 => .store .double 5 11 40
  | 17 => .load .double 5 10 64
  | 18 => .store .double 5 11 48
  | 19 => .addi 10 0 0
  | 20 => .jump 32
  | 21 => .addi 5 0 32
  | 22 => .slli 5 5 8
  | 23 => .addi 5 5 18
  | 24 => .slli 5 5 48
  | 25 => .store .double 5 11 0
  | 26 => .addi 11 11 8
  | 27 => .jump ((jumpOffset d).signExtend 64)
  | 28 => .load .double 1 2 8
  | 29 => .addi 2 2 16
  | _ => .ret

def instructionAt (d : Relocation) (i : Nat) : Instruction :=
  ⟨operation d i,(site d i).encoding.width⟩

/-- The relocated JAL additionally writes the return address. -/
def retire (d : Relocation) (i : Nat) (s : CPU) : CPU :=
  if i = 27 then
    {s.put 1 (s.pc+4) with pc := s.pc + (jumpOffset d).signExtend 64}
  else (instructionAt d i).step s

def touches (q : Layout) (i : Nat) : List Access :=
  match i with
  | 1 => [.write (q.pack+8) .double]
  | 2 => [.read (q.transcript+16) .double]
  | 6 | 25 => [.write q.dst .double]
  | 7 => [.read (q.transcript+24) .double]
  | 8 => [.write (q.dst+8) .double]
  | 9 => [.read (q.transcript+32) .double]
  | 10 => [.write (q.dst+16) .double]
  | 11 => [.read (q.transcript+40) .double]
  | 12 => [.write (q.dst+24) .double]
  | 13 => [.read (q.transcript+48) .double]
  | 14 => [.write (q.dst+32) .double]
  | 15 => [.read (q.transcript+56) .double]
  | 16 => [.write (q.dst+40) .double]
  | 17 => [.read (q.transcript+64) .double]
  | 18 => [.write (q.dst+48) .double]
  | 28 => [.read (q.pack+8) .double]
  | _ => []

structure Fetched (b : Addr) (d : Relocation) (q : Layout) (i : Nat) (s : CPU)
    (m out : Machine) : Prop where
  inside : i < 31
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


end Libp2p.PeerIdProto.RISCV64
