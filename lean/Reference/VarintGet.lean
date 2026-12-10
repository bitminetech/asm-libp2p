import EthLib.Networking.Encoding.Protobuf
import Std.Tactic

namespace Libp2p.VarintGet

open EthLib.Networking.Encoding
open Varint (VarintError)
open Protobuf (ProtobufError)

inductive Result where
  | complete (value count : Nat)
  | truncated
  | malformed
  deriving DecidableEq, Repr

def padGroup (b : UInt8) : Result → Result
  | .complete value count => .complete (b.toNat % 128 + 128 * value) (count + 1)
  | .truncated => .truncated
  | .malformed => .malformed

/-- Early slots have seven value bits. The final slot can terminate only
    with byte zero. Two continuation bytes at that slot retain the
    historical incomplete outcome when the accessible prefix ends there. -/
def scan : Nat → List UInt8 → Result
  | _, [] => .truncated
  | 0, b :: rest =>
    if b = 0 then .complete 0 1
    else if (b = 128 ∨ b = 129) ∧ rest.isEmpty then .truncated
    else .malformed
  | slots + 1, b :: rest =>
    if b.toNat < 128 then .complete b.toNat 1
    else padGroup b (scan slots rest)

def reference (input : List UInt8) : Result :=
  match Protobuf.readVarint input with
  | .ok (value, tail) =>
    if value.toNat < 2 ^ 63 then .complete value.toNat (input.length - tail.length)
    else .malformed
  | .error (.varint .unterminated) =>
    match input[9]? with
    | none => .truncated
    | some b => if b = 128 ∨ b = 129 then .truncated else .malformed
  | .error _ => .malformed

def Result.words : Result → UInt64 × UInt64
  | .complete value count => (UInt64.ofNat value, UInt64.ofNat count)
  | .truncated => (0, 0)
  | .malformed => (0, UInt64.ofNat (2^64 - 1))

example : reference [] = .truncated := by decide +kernel
example : reference [128, 0, 255] = .complete 0 2 := by decide +kernel
example : reference [172, 2, 255] = .complete 300 2 := by decide +kernel
example : reference (List.replicate 9 255 ++ [0, 42]) = .complete (2^63 - 1) 10 :=
  by decide +kernel
example : reference (List.replicate 9 128 ++ [1]) = .malformed := by decide +kernel
example : reference (List.replicate 9 128 ++ [128]) = .truncated := by decide +kernel
example : reference (List.replicate 9 128 ++ [129]) = .truncated := by decide +kernel
example : reference (List.replicate 9 128 ++ [130]) = .malformed := by decide +kernel
example : reference (List.replicate 10 128 ++ [0]) = .malformed := by decide +kernel

end Libp2p.VarintGet
