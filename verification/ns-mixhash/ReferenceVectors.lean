import Lean
import Reference.NsMixHash

open Libp2p.NsMixHash

def octet (c i : Nat) : UInt8 :=
  if c = 0 then 0 else if c = 1 then 255 else if c = 2 then i.toUInt8
  else if c = 3 then (255-i).toUInt8
  else if c < 516 then
    if i = (c-4)/8 then (2^((c-4)%8) : Nat).toUInt8 else 0
  else ((c-516) * (2*i + 1) + 13*i*i + 101*i).toUInt8

def hex (v : Block) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut text := ""
  for x in v.toArray do
    text := (text.push digits[x.toNat / 16]!).push digits[x.toNat % 16]!
  return text

def main : IO Unit := do
  let lines := ((include_str "digest.inc").trimAscii.toString.splitOn "\n").toArray
  unless lines.size = 1040 do throw <| IO.userError "wrong digest count"
  for c in [:lines.size] do
    let key : Block := Vector.ofFn fun i => octet c i.val
    let large : Array Nat := #[511,512,513,1023,1024,1025,4095,4096,16384,65535,65536]
    let n := if c < 772 then 32 else if c < 1029 then c - 772 else large[c-1029]!
    let data : ByteArray := ⟨Array.ofFn fun i : Fin n => octet c (32 + i.val)⟩
    let expected := lines[c]!
    let actual := reference key data
    unless expected = "\"" ++ hex actual ++ "\"," ∧
        Crypto.Reference.sha256 (message key data) = (0, actual) do
      throw <| IO.userError s!"MixHash digest mismatch at {c}"
  IO.println s!"PASS MixHash {lines.size} hash and payload pairs"
