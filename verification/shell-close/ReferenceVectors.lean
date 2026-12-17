import Reference.ShellClose

open Libp2p.ShellClose

def put (a : Array Word) (p x : Word) := a.set! (p.toNat / 8) x

def main : IO Unit := do
  for n in [:2048] do
    let cap := 1 + n % 9
    let stride := 4128 + 8 * (n % 4)
    let entries := 264 + 16 * (24 + cap)
    let size := entries + cap * stride
    let mut a := Array.ofFn fun j : Fin (size / 8 + 2) => noneSocket - word (n+j.val)
    a := (((a.set! 1 (word size)).set! 2 (word cap)).set! 3 (word (stride-32))).set! 4 (word stride)
    a := (((a.set! 5 (word (n%5))).set! 11 264).set! 12 (word entries)).set! 13 (word (n/5%5))
    let mut expected := (a.set! 5 0).set! 13 0
    let mut live : Array Word := #[]
    for j in [:24+cap] do
      let idx := if j < 4 then 6+j else if j < 24 then 10+j else 1+(entries+(j-24)*stride)/8
      let active := if j < 4 then j < n%5 else if j < 8 then j-4 < n/5%5 else (n+j)%3 ≠ 0
      let fd := word (37+j)
      if active then live := live.push fd
      a := a.set! idx (if active then fd else noneSocket)
      expected := expected.set! idx noneSocket
      if j ≥ 24 then
        let pending := if active then word n else 0
        a := (a.set! (idx+2) (if active then word (1+j%2) else 0)).set! (idx+3) pending
        expected := (expected.set! (idx+2) 0).set! (idx+3) pending
    let load := fun (p : Word) => a[p.toNat/8]!
    let fds := sockets load 0 24 48 ++ sockets load (word stride) cap (word (8+entries))
    let close := fun m => closed put m 8 (word stride) (word entries) cap
    unless released fds == live.toList && close a == expected && close expected == expected do
      throw (IO.userError s!"shell_close table {n}")
    unless cleanup 0 3 none == ⟨0,0,3⟩ && cleanup 1 3 (some 0) == ⟨0,0,2⟩ &&
        cleanup 1 3 (some (BitVec.ofNat 32 (n+1))) == ⟨8,1,3⟩ do
      throw (IO.userError s!"shell_close cleanup {n}")
  IO.println "ShellClose reference PASS 2048"
