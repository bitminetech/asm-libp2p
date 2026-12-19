import Reference.GossipPeerDown

open Libp2p Libp2p.GossipPeerDown

def row (seed i : Nat) : Row :=
  let k := seed * 37 + 11*i
  let membership := word (k % 32)
  let departure : ScoreMeshLeave.Request :=
    ⟨if seed &&& 4 = 0 then 1 else 0, if k % 5 = 0 then 0 else 1, word (k/32 % 4),
     membership, if seed &&& 8 = 0 then 17 else 5, 2, 3, 0x3ff0000000000000,
     0x4008000000000000, 0x4000000000000000⟩
  let count (bit divisor : Nat) :=
    ((membership >>> bit) &&& 1) + if k % divisor = 0 then 1 else 0
  ⟨⟨departure, count 1 13⟩, count 0 19, count 2 17⟩

def check (profile : Profile) (seed : Nat) : IO Unit := do
  let n := seed % 33
  let rows := (List.range n).map (row seed)
  let promises := (List.range 1024).map fun i =>
    if seed%4 = 0 then 3 else if seed%4 = 1 then PromiseDropPeer.vacant else word ((i+seed)%9)
  let q : Request := ⟨3, if seed &&& 8 = 0 then 17 else 5,
    if seed &&& 4 = 0 then 1 else 0, 8*(9248+24*n), 8*7424, 2048, 8*10273, promises, rows⟩
  let write := fun (m : Array Word) (a v : Word) => m.set! (a.toNat/8) v
  let mut m := Array.replicate 10273 (0 : Word)
  for r in rows, i in [:n] do
    let t := 7424+57*i
    let c := 9248+24*n+8*i
    m := ((((((m.set! t r.leave.departure.used).set! (t+36) r.leave.mesh).set! (t+37)
      r.fanout).set! (t+39) r.peers).set! c r.leave.departure.member).set! (c+5) r.leave.departure.failure)
  let (status, remaining, result) := reference profile write 0 q m
  unless status = 0 && remaining == promises.map (fun a => if a == 3 then 0xffffffffffffffff else a) do
    throw <| IO.userError s!"promise mismatch in {seed}"
  for r in rows, i in [:n] do
    let t := 7424+57*i
    let c := 9248+24*n+8*i
    let k := seed*37+11*i
    let retained := (k/32)%4 != 0 || k%13 == 0 || k%17 == 0 || k%19 == 0
    let used : Word := if k%5 != 0 && retained then 1 else 0
    let charge := k%5 != 0 && k &&& 2 != 0 && (k/32) &&& 2 != 0 && seed &&& 12 == 0
    let count := fun (d : Nat) (old : Word) => if k%5 = 0 then old else if k%d = 0 then 1 else 0
    unless result[t]! == used && result[t+36]! == count 13 r.leave.mesh &&
      result[t+37]! == count 17 r.fanout && result[t+39]! == count 19 r.peers &&
      result[c]! == (if k%5 = 0 then r.leave.departure.member else 0) &&
      result[c+5]! == (if charge then 0x4018000000000000 else 0x4000000000000000) do
      throw <| IO.userError s!"topic mismatch at seed {seed} row {i}"

def main : IO Unit := do
  let jobs ← [BehaviourPenalty.Profile.arm64, .x86_64, .riscv64].mapM fun p =>
    IO.asTask (do for seed in [:1056] do check p seed)
  for job in jobs do IO.ofExcept job.get
  IO.println "PASS GossipPeerDown 1056 reference cases per profile"
