import Reference.ShellInit

open Libp2p.ShellInit

def put (a : Array Word) (p x : Word) := a.set! (p.toNat / 8) x

def main : IO Unit := do
  for n in [:512] do
    let k := n % 8
    let cap := if k == 0 then 0 else if k == 1 then 65537 else 1 + n/8%17
    let buf := if k == 2 then 4095 else if k == 3 then 1073741825 else 4096 + n/8%16
    let p : Libp2p.ShellLayout.Params := ⟨word cap,word buf⟩
    let stride := 32 + 8*((buf+7)/8)
    let start := 264 + 16*(24+cap)
    let need := if k < 4 then 264 else start + cap*stride
    let size := word (if k == 4 then need-8 else if k == 5 then 8 else if k == 7 then need+16 else need)
    let expected : Word := if k < 4 then 2 else if k < 6 then 1 else 0
    let plain := result p size 5 none
    let win := result p size 5 (some 0)
    let fail := result p size 5 (some (BitVec.ofNat 32 (n+1)))
    unless plain == ⟨expected,0,5⟩ && win == (if k < 6 then plain else ⟨0,1,6⟩) &&
        fail == (if k < 6 then plain else ⟨8,0,5⟩) do
      throw (IO.userError s!"init status {n}")
    if expected == 0 then
      let a := (Array.ofFn fun j : Fin ((need+32)/8) =>
        word (0xa55aa55acc33cc33 ^^^ j.val ^^^ (n*4294967296))).set! 1 size
      let got := initialMemory put p a 8
      let mut want := a
      for j in [5:33] do want := want.set! (1+j) noneSocket
      for (j,x) in [(1,cap),(2,stride-32),(3,stride),(4,0),(9,0),(10,264),(11,start),(12,0)] do
        want := want.set! (1+j) (word x)
      for j in [:cap] do
        let b := 1 + (start+j*stride)/8
        want := ((want.set! b noneSocket).set! (b+2) 0).set! (b+3) 0
      unless got == want do throw (IO.userError s!"init fields {n}")
  IO.println "FUNCTION libp2p_shell_init PASS"
