import Models.DerIntRISCV64
import Requirements.DerEncodeLinked

noncomputable section

namespace Libp2p.DerEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Libp2p.DerInt (Access)
open Libp2p.DerRAM.LinuxRAM

def fetchBytes : List (BitVec 8) := (imageRISCV64 ++ [19, 0]).map UInt8.toBitVec

def halfword (offset : Nat) : BitVec 16 :=
  fetchBytes[offset + 1]! ++ fetchBytes[offset]!

def expand (inst : instruction) : instruction :=
  let result := match inst with
  | .C_ADDI16SP v => execute_C_ADDI16SP v
  | .C_ADDI4SPN (dst, off) => execute_C_ADDI4SPN dst off
  | .C_SDSP (off, src) => execute_C_SDSP off src
  | .C_LDSP (off, dst) => execute_C_LDSP off dst
  | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs instruction => instruction
  | _ => Libp2p.DerInt.RISCV64.expand inst

def fetchDecode : SailM (Option (Nat × instruction)) := do
  match ← fetch () with
  | .F_RVC word => return some (2, expand (← encdec_compressed_backwards word))
  | .F_Base word => return some (4, expand (← encdec_backwards word))
  | _ => return none

def fetchedStep : SailM (Option Access) := do
  match ← fetchDecode with
  | some (width, inst) =>
    let event ← Libp2p.DerInt.RISCV64.observed inst
    if ← retireDecoded Libp2p.DerInt.RISCV64.scalar width inst then
      return some event
    else
      return none
  | none => return none

inductive Executes : List Access → RAMMachine → RAMMachine → Prop where
  | stop (s : RAMMachine) : Executes [] s s
  | next {es : List Access} {s t u : RAMMachine} {e : Access}
      (pc : s.regs.get? .PC = some e.pc)
      (step : fetchedStep.run s = .ok (some e) t)
      (tail : Executes es t u) : Executes (e :: es) s u

end Libp2p.DerEncode.RISCV64
