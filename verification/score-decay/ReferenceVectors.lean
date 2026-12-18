import Reference.ScoreDecay

open Libp2p Libp2p.ScoreDecay

private def one : Word := 0x3ff0000000000000
private def unit : Word := 0x0010000000000000

private def check (n m l u f a : Nat) : Bool := Id.run do
  let q : Request := ⟨4736,2048,n,2688,m,4096,word (a/2),
    fun i => 19 + (if l.testBit i then word (i+1) <<< 32 else 0),
    fun j => if u.testBit j then 9 else 0,
    fun j => if f.testBit j then 7 else 5⟩
  let mut src : Array Word := Array.replicate 592 0xa5a5a5a5a5a5a5a5
  src := src.set! 122 (if a%2 = 1 then one else 0)
  src := src.set! 129 (one-unit)
  for i in [:n] do
    src := src.set! (272 + i*23) (one + word i * unit)
  for j in [:m] do
    for k in [:4] do
      src := src.set! (336+j*57 + [45,48,54,56][k]!) (one-word (k+j+1)*unit)
  for r in [:n*m] do
    for k in [:4] do
      src := src.set! (515+r*8+k) (one + word r*unit)
  let mut dst := src
  for i in [:n] do
    if l.testBit i then
      let p := 272 + i*23
      dst := dst.set! p (if a%2 = 1 && i == 0 then 0 else src[p]! - unit)
      for j in [:m] do
        if a ≥ 2 && u.testBit j && f.testBit j then
          for k in [:4] do
            let r := i*m+j
            let pos := 515+r*8+k
            dst := dst.set! pos (if a%2 = 1 && r < k+j+1 then 0 else src[pos]! - word (k+j+1)*unit)
  let got := reference (fun x off => x[off/8]!) (fun x off v => x.set! (off/8) v)
    (fun x y z => (Decay.canonical x y z).1) q src
  return got == dst

def main : IO Unit := do
  let mut count := 0
  for n in [:4] do
    for m in [:4] do
      for l in [:2^n] do
        for u in [:2^m] do
          for f in [:2^m] do
            for a in [:4] do
              unless check n m l u f a do
                throw <| IO.userError s!"score decay failed {n} {m} {l} {u} {f} {a}"
              count := count + 1
  IO.println s!"score-decay reference passed {count} cases"
