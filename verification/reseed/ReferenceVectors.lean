import Lean
import Reference.Reseed

open Libp2p.Reseed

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
  unless lines.size = 772 do throw <| IO.userError "wrong digest count"
  for c in [:lines.size] do
    let key : Block := Vector.ofFn fun i => octet c i.val
    let entropy : Block := Vector.ofFn fun i => octet c (32 + i.val)
    let expected := lines[c]!
    let actual := reference key entropy
    unless expected = "\"" ++ hex actual ++ "\"," ∧
        Crypto.Reference.sha256 (message key entropy) = (0, actual) do
      throw <| IO.userError s!"reseed digest mismatch at {c}"
  IO.println s!"PASS reseed {lines.size} key and entropy pairs"
