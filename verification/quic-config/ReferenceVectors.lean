import Reference.QuicConfig

open Libp2p.QuicConfig

private def logWrite (xs : List (Word × Word)) (a v : Word) := (a,v)::xs

private def check (k : Nat) : Bool := Id.run do
  let windows : Array Word := #[65536,65537,131072,1073741823,1073741824]
  let window := windows[k%5]!
  let mode : Word := if k/5%2 == 0 then 1 else 3
  let q : Request := fun i =>
    if i == 768 then window
    else if i == 704 then mode
    else if i == 8 then word (1+k/10%2)
    else (0x9e3779b97f4a7c15 * word (k+1)) ^^^ (0x0101010101010101 * word (i/8+1))
  let fields : List Word := [192,1,q 8,q 16,q 24,q 32,q 40,q 88,q 96,q 712,q 720,q 184,
    q 728,q 736,q 744,q 752,window+16384,word (k/5%2),q 760,0,0,0,0,0]
  let expected := fields.zipIdx.map fun (v,i) => (word (8*i),v)
  return reference logWrite 0 q [] == expected.reverse

def main : IO Unit := do
  for k in [:2560] do
    unless check k do
      throw (IO.userError s!"QUIC config mismatch at {k}")
  IO.println "QUIC config passed 2560 cases"
