import Lean
import Reference.PeerIdProto

open Libp2p.PeerIdProto

def octet (p i : Nat) : UInt8 :=
  (#[0,255,i,255-i,2^(i%8),13*i*i+101*i+3,if i%2 = 1 then 255 else 0,127*i+19][p]!).toUInt8

def hex (v : List UInt8) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut text := ""
  for x in v.toArray do
    text := (text.push digits[x.toNat / 16]!).push digits[x.toNat % 16]!
  return text

def main : IO Unit := do
  let lines := ((include_str "digest.inc").trimAscii.toString.splitOn "\n").toArray
  unless lines.size = 1032 do throw <| IO.userError "wrong digest count"
  for c in [:lines.size] do
    let data : ByteArray := ⟨Array.ofFn fun i : Fin (c/8) => octet (c%8) i.val⟩
    let expected := lines[c]!
    let actual := reference data
    unless expected = "\"" ++ hex actual ++ "\"," ∧
        Crypto.Reference.sha256 (message data) = (0, digest data) do
      throw <| IO.userError s!"PeerIdProto digest mismatch at {c}"
  IO.println s!"PASS PeerIdProto {lines.size} public key encodings"
