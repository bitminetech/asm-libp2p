import Models.ShellFlushPlan

open Libp2p.ShellFlush

def service (mode used sent : Nat) : Reply :=
  if mode = 7 then .accepted 1
  else if mode = 3 then .accepted (used-sent)
  else if 4 ≤ mode ∧ sent = 0 ∧ 2 ≤ used then .accepted (used/2)
  else if mode = 0 ∨ mode = 4 then .accepted 0
  else if mode = 1 ∨ mode = 5 then .blocked
  else .failed 58

def put (a : Array Word) (p x : Word) := a.set! (p.toNat/8) x

def bytes (a : Array Word) (p : Nat) :=
  UInt8.ofNat (a[p/8]!.toNat >>> (8*(p%8)))

def compact (used : Nat) (a : Array Word) (sent : Nat) : Array Word := Id.run do
  let after := Libp2p.ShellMove.reference (bytes a) 40 used sent
  let mut out := a
  for j in [:9] do
    let mut value := 0
    for k in [:8] do
      value := value + ((after (40+8*j+k)).toNat <<< (8*k))
    out := out.set! (5+j) (word value)
  return out

def main : IO Unit := do
  for i in [:2048] do
    let mode := i%8
    let used := i/8%67
    let room := if i/8%5 = 0 then 63 else 64+i%4
    let cursor := 3+i/8%8
    let q : Libp2p.ShellConnEvent.Request :=
      ⟨cursor*8+room,24,cursor*8-24,0,word (i+1),0⟩
    let active := decide (0 < used ∧ 64 ≤ room)
    let sent := if !active then 0 else if mode = 3 ∨ mode = 7 then used
                else if mode ≥ 4 then used/2 else 0
    let fatal := active && (mode == 2 || mode == 6)
    let calls := if !active then 0 else if mode = 7 then used
                 else if 4 ≤ mode ∧ sent ≠ 0 then 2 else 1
    let send := service mode used
    let r := reference q used send
    let expected : Result := ⟨if 0 < used ∧ room < 64 then 1 else 0,sent,if fatal then 58 else 0⟩
    unless r == expected && (plan q used send).length == calls do
      throw (IO.userError s!"flush progress {i}")
    let initial := Array.ofFn fun j : Fin 42 => (-1 : Word) - word (i+j.val)
    let mut a := (((initial.set! 1 53).set! 2 q.handle).set! 3 2).set! 4 (word used)
    a := ((a.set! 17 (word q.extent)).set! 18 24).set! 19 (word q.count)
    let mut want := a
    let mut pos := 17+cursor
    if sent ≠ 0 then
      want := ((want.set! pos 32).set! (pos+1) 5).set! (pos+2) q.handle
      want := (want.set! (pos+3) (word sent)).set! 19 (word (q.count+32))
      pos := pos+4
      if !fatal then
        want := want.set! 4 (word (used-sent))
        for j in [:used-sent] do
          let k := 5+j/8
          let shift := 8*(j%8)
          let old := want[k]!
          let v := word (bytes a (40+sent+j)).toNat
          want := want.set! k ((old &&& ~~~((255 : Word) <<< shift)) ||| (v <<< shift))
    if fatal then
      want := ((want.set! pos 32).set! (pos+1) 6).set! (pos+2) q.handle
      want := (want.set! (pos+3) 58).set! 19 (want[19]!+32)
      want := ((want.set! 1 (-1 : Word)).set! 3 0).set! 4 0
    let got := finish put (compact used) 8 136 q used r a
    unless got == want do throw (IO.userError s!"flush event sequence {i}")
    if sent ≠ 0 && !fatal then
      let old := fun k => UInt8.ofNat (k+i)
      let after := Libp2p.ShellMove.reference old 40 used sent
      for p in [:112] do
        let src := if 40 ≤ p ∧ p < 40+used-sent then p+sent else p
        unless after p == old src do throw (IO.userError s!"flush payload {i} {p}")
  IO.println "ShellFlush reference PASS 2048"
