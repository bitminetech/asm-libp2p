import Models.OnSentARM64
import Models.OnSentX86_64
import Models.OnSentRISCV64
import Models.SlotRISCV64

open Libp2p Lean

private def armBytes (words : List (BitVec 32)) : List Nat :=
  words.flatMap fun (word : BitVec 32) => (List.range 4).map fun offset => (word >>> (8 * offset)).toNat % 256

private def image (sent conn slot : List Nat) : Json :=
  Json.mkObj [("libp2p_on_sent", toJson sent), ("libp2p_conn", toJson conn), ("libp2p_slot", toJson slot)]

def main : IO Unit := do
  let arm := image (armBytes OnSent.ARM64.words)
    (armBytes (@Conn.ARM64.words OnSent.ARM64.connectionPlacement))
    (armBytes Slot.ARM64.words)
  let x86 := image (OnSent.X86_64.image.map UInt8.toNat)
    ((@Conn.X86_64.image OnSent.X86_64.connectionPlacement).map UInt8.toNat)
    (Slot.X86_64.image.map UInt8.toNat)
  let rv := image (OnSent.RISCV64.image.map BitVec.toNat)
    ((@Conn.RISCV64.image OnSent.RISCV64.connectionPlacement).map BitVec.toNat)
    (Slot.RISCV64.image.map BitVec.toNat)
  IO.println <| (Json.mkObj [("arm64", arm), ("x86_64", x86), ("riscv64", rv)]).compress
