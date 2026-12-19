import Reference.PeerDown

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
  let n := 1 + seed % 32
  let rows := (List.range n).map (row seed)
  let promises := (List.range 1024).map fun i =>
    if seed%4 = 0 then 3 else if seed%4 = 1 then PromiseDropPeer.vacant else word ((i+seed)%9)
  let q : Request := ⟨3, if seed &&& 8 = 0 then 17 else 5,
    if seed &&& 4 = 0 then 1 else 0, 8*(9248+24*n), 8*7424, 2048, 8*10365, promises, rows⟩
  let write := fun (m : Array Word) (a v : Word) => m.set! (a.toNat/8) v
  let mut m := Array.replicate 10365 (0 : Word)
  let peer := 10341
  let gen := if seed%3 = 0 then 0xffffffff else 11 + seed
  let len := seed%49
  let offset := 8 * (seed%2)
  let room := match seed%5 with
    | 0 => 0
    | 1 => 79
    | 2 => 80
    | _ => 88
  let prior := fun i => word (0xa55a0bad00000000 + peer + i + seed)
  let ident := (List.range len).map fun i => ((prior (3+i/8)) >>> (8*(i%8))).setWidth 8
  let retention : Word := if seed &&& 16 != 0 then 0 else
    if seed &&& 32 != 0 then 0xffffffffffffffff else 101
  let request : PeerDown.Request :=
    ⟨q,8*peer,BitVec.ofNat 32 gen,retention,ident,24 + 8*offset + room,8*offset⟩
  let initial := ((Array.replicate 24 (0xb1b1b1b1b1b1b1b1 : Word)).set! 2 (word (8*offset)))
  let actions := ShellEvent.appendRecord write 0 request.action initial
  if room ≥ 80 then
    let key := word (gen * 2^32 + 3)
    unless actions[2]! == word (8*offset + 80) && actions[3+offset]! == 80 &&
        actions[4+offset]! == 8 && PeerDown.disconnected request == some (key,ident) do
      throw <| IO.userError s!"notification mismatch in {seed}"
    for i in [:8] do
      unless actions[5+offset+i]! == 0 do throw <| IO.userError "nonzero record body"
    let source : Copy.Memory := fun i => if i < len then UInt8.ofBitVec ident[i]! else 0
    let (rc,bytes) := Copy.runJob source request.job 0 48
    unless rc == 0 && Copy.snapshot bytes 48 48 == Copy.snapshot source 0 48 do
      throw <| IO.userError s!"copy mismatch in {seed}"
  else
    unless actions == initial && PeerDown.disconnected request == none do
      throw <| IO.userError s!"short buffer mismatch in {seed}"
  for i in [:23] do m := m.set! (peer+i) (prior i)
  m := (m.set! peer (word (2^32 + gen))).set! (peer+2) (word len)
  for r in rows, i in [:n] do
    let t := 7424+57*i
    let c := 9248+24*n+8*i
    m := ((((((m.set! t r.leave.departure.used).set! (t+36) r.leave.mesh).set! (t+37)
      r.fanout).set! (t+39) r.peers).set! c r.leave.departure.member).set! (c+5) r.leave.departure.failure)
  let (status, remaining, result) := reference profile write 0 q m
  unless status = 0 && remaining == promises.map (fun a => if a == 3 then 0xffffffffffffffff else a) do
    throw <| IO.userError s!"promise mismatch in {seed}"
  let free := fun (buf : Array Word) (addr : Word) (v : BitVec 32) =>
    let j := addr.toNat/8
    buf.set! j ((v ++ (buf[j]!.setWidth 32)) : Word)
  let close := PeerDown.reference write (fun b r p x => PeerRelease.reference free write r p x b)
    (word (8*peer)) (word q.cellOffset) request (PeerDown.detach write (word (8*peer)) result)
  let keep := seed &&& 20 == 0
  let header := if keep then word (2*2^32 + (gen+1)%2^32) else word gen
  unless close[peer]! == header && close[peer+19]! == (if keep then q.now + retention else prior 19) do
    throw <| IO.userError s!"peer mismatch in {seed}"
  for j in [1,10,11] do
    unless close[peer+j]! == 0xffffffffffffffff do throw <| IO.userError "dangling link"
  for i in [:8*n] do
    let j := 9248+24*n+i
    unless close[j]! == (if keep then result[j]! else 0) do throw <| IO.userError "cell mismatch"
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
    IO.asTask (do for seed in [:3136] do check p seed)
  for job in jobs do IO.ofExcept job.get
  IO.println "PASS PeerDown 3136 reference cases per profile"
