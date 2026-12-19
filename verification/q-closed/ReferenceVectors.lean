import Reference.QClosed

open Libp2p Libp2p.ConnTeardown

private abbrev Log := List (Word × Word)
private def store (m : Log) (a x : Word) : Log := (a,x)::m
private def read (m : Log) (a : Word) := (m.find? (·.1 == a)).map Prod.snd
private def actions : Word := 196608
private def heap (held : Bool) : HeapFree.Request :=
  ⟨73728,16,65536,if held then some ⟨0,6⟩ else none,fun _ => 6,fun _ => none,
    fun _ => none,fun _ => none⟩

private def stream (i depth : Nat) : StreamFree.Request :=
  ⟨⟨heap false,[],6144+i*368,if i == 1 then 1 else 128⟩,heap false,heap false,2048,0,
    6144,4,8192,2,if i == 1 then 0 else 3,-1,-1,if i+1 < depth then word (i+1) else -1,
    -1,0,word (17+i),word (depth-i),word (depth-1),word (depth-1),-1,-1,23⟩

private def restart (flags : Word) : GossipPeerUp.Request :=
  let h : GSAlloc.Request := ⟨73728,16,65536,20,fun _ => none,fun _ => none⟩
  let table : StreamNew.Request := ⟨⟨6144,45,(List.range 4).map fun i => word (4294967313+i)⟩,
    139264,2048,1,0,1,-1,0,1⟩
  ⟨⟨table,flags,0,2,0,0,1,h,⟨h,0,none,0,0,0,0,0,[]⟩,stream 0 1,heap false⟩,8192,2,11264,1,1⟩

private def depart (q : PeerDown.Request) (m : Log) :=
  let p := word q.peerOffset
  let m := PeerDown.detach store p m
  let m := ShellEvent.appendRecord store actions q.action m
  let m := if ShellEvent.Fits q.action then
      store m (actions+word q.action.cursor+16) (PeerDown.handle q) else m
  PeerDown.reference store (fun m _ a _ => store m a (q.generation.setWidth 64))
    p (word q.departure.cellOffset) q m

private def effects : Effects Log where
  store := store
  kill := fun r => StreamKill.reference store
    (fun m => store (store m (StreamKill.slot r) r.free.generation) (2048+1520) r.free.next)
    actions r
  up := fun q m => GossipPeerUp.reference store
    (fun m p n => (List.range (n/8)).foldl (fun a i => store a (p+word (8*i)) 0) m)
    (fun m _ => m) 0 q m
  down := depart
  reserve := ShellEvent.appendRecord store actions
  free := HeapFree.expected store 0

private def sample (mode depth limit flags : Nat) : Bool := Id.run do
  let start := if flags &&& 2 == 0 then 0 else 8
  let capacity := 24 + start + limit
  let mut used := start
  let mut streams := []
  let mut fields : Log := []
  for i in [:depth] do
    let s : StreamKill.Request := ⟨stream i depth,3,⟨capacity,24,used,word (33+i),7⟩⟩
    streams := s :: streams
    let size := if i == 1 then 32 else 24
    if 24 + used + size ≤ capacity then
      let dst := actions + word (24 + used)
      fields := (dst,word size)::(dst+8,if i == 1 then 12 else 15)::
        (dst+16,if i == 1 then 34 else word ((17+i)*2^32+i))::fields
      if i == 1 then fields := (dst+24,7)::fields
      used := used + size
  let now : Word := if flags &&& 1 != 0 then -1 else 130
  let retain := flags &&& 4 != 0
  let held := flags &&& 8 != 0
  let down : PeerDown.Request := ⟨⟨1,now,if retain then 1 else 0,10304,9216,12288,139264,
    [],[]⟩,8376,27,100,[239,205,171,137],capacity,used⟩
  let remote : Word := if mode == 6 then 1025 else 1024
  let q : Request := ⟨2048,0,[⟨6,-1⟩,⟨if mode == 3 || mode ≥ 5 then 6 else 4,1⟩],
    streams.reverse,8192,if mode < 3 then -1 else 1,if mode == 3 then 1 else 0,23,
    ⟨remote,123,456,6⟩,if mode == 1 then 1025 else if mode == 2 then 1281 else 1024,
    0x76543210abcdefab,7,now,capacity,24,used,restart remote,down,heap held⟩
  let handle := word (0xabcd00000000 + if mode == 8 then 2 else flags &&& 1)
  let lookup : QConnOf.Lookup :=
    ⟨139264,⟨2048,2⟩,5504,⟨⟨by decide,by decide,by decide,by decide,by decide,by decide⟩,
      by decide,by decide,by decide⟩,handle,fun _ => if mode == 9 then -1 else 0,
      fun _ => if mode == 7 then 7 else if mode == 10 then 0 else 6,
      fun _ => if mode == 11 then 0 else q.flags,
      fun _ => if mode == 12 then handle ^^^ 4294967296 else handle⟩
  let free : ConnFree.Request := ⟨heap (held && mode == 7),2048,2⟩
  let initial : Log := [(actions+16,word start)]
  let (status,m) := QClosed.reference (fun r m => (reference effects 0 actions r m).2)
    (ConnFree.reference store (fun m p => store m p 0) id 0) ⟨lookup,q,free,capacity⟩ initial
  if mode ≥ 8 then return status == 0 && m == initial
  unless status == 0 && read m 2052 == some 0 && read m 1584 == some 1 &&
      read m 2176 == some 0 do return false
  if mode == 7 then
    return read m 2184 == none && read m (actions+16) == some (word start) &&
      read m 1976 == (if held then some 65472 else none)
  let next := actions + word (24+used)
  let size := if mode == 1 then 32 else if mode == 4 then 80 else 0
  let fits := 24 + used + size ≤ capacity && size != 0
  unless status == 0 && fields.all (fun (p,v) => read m p == some v) &&
      read m (actions+16) == some (word (used + if fits then size else 0)) &&
      read m next == (if fits then some (word size) else none) do return false
  unless [128,136,152,1624].all (fun i => read m (2048+i) == some 0) &&
      read m 1976 == (if held then some 65472 else none) &&
      read m 2064 == (if mode < 3 then none else some (-1)) do return false
  if depth != 0 && read m 3568 != some (-1) then return false
  if mode == 1 then
    return read m 2056 == some 1281 && (!fits || (read m (next+8) == some 9 &&
      read m (next+16) == some q.tag && read m (next+24) == some q.reason))
  if mode == 4 then
    return read m 8384 == some (-1) && read m 8376 == some (if retain then 0x20000001c else 27) &&
      read m 8528 == (if retain then some (now+100) else none) &&
      (!fits || (read m (next+8) == some 8 && read m (next+16) == some 0x1b00000001))
  if mode ≥ 5 then
    return read m 8384 == some 1 && read m 8448 == some (if mode == 6 then 23 else 22) &&
      read m 8472 == some 123 && read m 8480 == some 456 && read m 8488 == some 6 &&
      read m 11312 == some 0 && read m 11352 == some 0
  return read m 8384 == none && read m 2056 == none

def main : IO Unit := do
  let mut n := 0
  for mode in [:13] do
    for depth in [:if mode < 5 then 5 else 1] do
      for limit in [0,23,24,31,32,56,79,80,112,192] do
        for flags in [:16] do
          unless sample mode depth limit flags do
            throw (IO.userError s!"failed mode {mode}, depth {depth}, quota {limit}, flags {flags}")
          n := n + 1
  IO.println s!"PASS QClosed {n} reference cases"
