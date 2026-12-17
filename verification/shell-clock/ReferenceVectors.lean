import Reference.ShellClock

open Libp2p.ShellClock

def checkTick (name : String) (i us unix : Nat) (success : Bool)
    (x : Option Tick) : IO Unit := do
  unless status x == (if success then 0 else 8) do
    throw (IO.userError s!"{name} status {i}")
  if let some t := x then
    unless t.micros == word us && t.now == word (us/1000) && t.epoch == word unix &&
        (List.finRange 32).all (fun j => t.random j == BitVec.ofNat 8 (i+j.val)) do
      throw (IO.userError s!"{name} tick {i}")

def main : IO Unit := do
  for i in [:2048] do
    let sec := i * 9893 + 1
    let nano := (i * 999983 + 999) % 1000000000
    let unix := 1700000000 + i
    let rc := i % 8
    let good := rc > 2
    let bytes := fun (j : Fin 32) => BitVec.ofNat 8 (i + j.val)
    let bad := 4294967295#64
    let hi := 4294967296#64
    let l : Samples := ⟨if rc == 0 then bad else 0,if rc == 1 then bad else 0,
      word sec, word nano, word unix, if rc == 2 then word (i/8%32) else 32,bytes⟩
    checkTick "linux" i ((sec*1000000000+nano)/1000) unix good (linuxTick l)
    let d : Samples := ⟨if rc == 0 then 0 else word (sec*1000000000+nano),
      if rc == 1 then 0 else word (unix*1000000000+nano),0,0,0,if rc == 2 then bad else hi,bytes⟩
    checkTick "macos" i (sec*1000000+nano/1000) unix good (darwinTick d)
    let f := [10000000,3579545,24000001,1000000000][i%4]!
    let c := sec*f+nano%f
    let w : Samples := ⟨if rc == 0 then hi else 1,if rc == 1 then hi else 1,
      word c,word f,word ((unix+11644473600)*10000000+nano/100),
      if rc == 2 then bad else hi,bytes⟩
    checkTick "windows" i (sec*1000000+(nano%f)*1000000/f) unix good (windowsTick w)
  IO.println "PASS shell-clock reference vectors 6144"
