import Requirements.LowS

open EthLib.Base.ByteOrder
open Libp2p.LowS

def main : IO Unit := do
  let n : Nat := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
  let mut cases := 0
  for base in [0, 2^256 - 1, n/2, n] do
    for pos in [:32] do
      for v in [:256] do
        let input := (toBE 32 base).set! pos (UInt8.ofNat v)
        let scalar := ofBE input.toList
        let want := match required scalar with
          | none => (6#64, input)
          | some x => (0#64, toBE 32 x)
        unless reference input == want do
          throw <| IO.userError s!"low s mismatch {base} {pos} {v}"
        cases := cases + 1
  IO.println s!"Scalar normalization passed {cases} cases"
