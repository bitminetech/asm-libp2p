import Reference.PeerRelease

open Libp2p.PeerRelease

/-- Check the state field first and every subsequent address in increasing order. -/
private def stateWrite (n : Nat) (p : Word) (value : BitVec 32) : Nat :=
  if n == 0 && p == 12 && value == 0 then 1 else 0

private def rowWrite (n : Nat) (p value : Word) : Nat :=
  if n != 0 && p.toNat == 256 + (n - 1) * 8 && value == 0 then n + 1 else 0

def main : IO Unit := do
  for topics in [1:4097] do
    let result := reference stateWrite rowWrite 256 8 ⟨topics⟩ 0
    unless result == 1 + 8 * topics do
      throw <| IO.userError s!"wrong release at {topics} topics"
  IO.println "peer release passed 4096 cases"
