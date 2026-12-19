import Reference.OnDisconnect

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

private def sample (mode depth _quota limit flags : Nat) : Bool := Id.run do
  let start := if flags &&& 2 == 0 then 0 else 8
  let capacity := 24 + start + limit
  let mut used := start
  let now : Word := if flags &&& 1 != 0 then -1 else 130
  let retain := flags &&& 4 != 0
  let handle := word ((if mode == 7 then 26 else 27)*2^32 + if mode == 8 then 2 else 1)
  let mut entries : List PeerOther.Entry := (List.range 3).map fun i =>
    let live := i == depth || mode == 0 || mode ≥ 4 || (mode == 1 && i < depth) ||
      (mode == 2 && i > depth)
    let owner := if i == depth then 1 else if mode == 4 || (mode == 5 && i == 1)
      then 0 else if mode == 6 then -1 else 1
    ⟨if live then 6 else 4,owner⟩
  let mut rounds : List OnDisconnect.Round := []
  let mut offsets := []
  for j in [:4] do
    let i := if j == 3 then depth else j
    if hi : i < 3 then
      if j != 3 && (i == depth || entries[i]?.map PeerOther.Entry.phase != some 6 ||
          entries[i]?.map PeerOther.Entry.peer != some 1) then continue
      let delta := if j == 3 then 80 else 0
      let down : PeerDown.Request := ⟨⟨1,now,if retain then 1 else 0,10304,9216,12288,139264,
        [],[]⟩,8376,27,100,[239,205,171,137],capacity,used⟩
      let extra : Word := (if flags &&& 1 != 0 && i != 1 then 1024 else 0) + (if flags &&& 8 != 0 then 512 else 0)
      let q : Request := ⟨2048,i,entries.set i ⟨6,-1⟩,[],8192,1,word depth,23,
        ⟨0,0,0,0⟩,extra,0,7,now,capacity,24,used,restart 0,down,heap false⟩
      if 24 + used + delta ≤ capacity then used := used + delta
      let pick : ConnHandle.Selection 139264 :=
        ⟨⟨.connection,2048,3⟩,rfl,⟨by decide,by decide,by decide,by decide⟩,i,hi,by decide⟩
      let tag := ConnHandle.expected pick (BitVec.ofNat 32 (9+i))
      let send : ConnSendClose.Request := ⟨extra,capacity,24,used,tag⟩
      let close : ConnClose.Request := ⟨139264,pick,word (6*2^32+9+i),q,send,capacity⟩
      rounds := ⟨entries,close⟩ :: rounds
      offsets := (2048+i*1680) :: offsets
      entries := entries.set i ⟨7,-1⟩
      if extra &&& 1024 == 0 && 24 + used + 24 ≤ capacity then used := used + 24
  let last :: earlier := rounds | return false
  let q : OnDisconnect.Request := ⟨139264,capacity,handle,⟨8192,2⟩,
    fun p => if p == 8376 then word ((if mode == 9 then 2 else 1)*2^32+27) else 0,
    2048,depth,earlier.reverse,last⟩
  let want := if mode < 7 then offsets else []
  let (rc,order) := OnDisconnect.reference (fun x acc => ConnClose.offset x :: acc) q []
  let close := fun r m =>
    let p := word (ConnClose.offset r)
    (ConnClose.reference (fun a l => (reference effects 0 actions a l).2)
      (fun v l => store l p v) (ConnSendClose.reference store p actions) r m).2
  let init := [(actions+16,word start)]
  let (_,out) := OnDisconnect.reference close q init
  return rc == 0 && order == want && (OnDisconnect.lookup q == 8376) == (mode < 7) &&
    (mode ≥ 7 || (OnDisconnect.other q last == 0 &&
      earlier.all (fun r => OnDisconnect.other q r == ConnClose.offset r.request))) &&
    read out (actions+16) == some (word (if mode < 7 then used else start)) &&
    want.all (fun p => read out (word p) == some (word (7*2^32+9+(p-2048)/1680))) &&
    (mode < 7 || out == init)

def main : IO Unit := do
  let mut n := 0
  let limits := #[0,23,24,31,32,56,79,80,112,192]
  for mode in [:10] do
    for depth in [:3] do
      for quota in [:limits.size] do
        for flags in [:16] do
          unless sample mode depth quota limits[quota]! flags do
            throw (IO.userError s!"failed mode {mode}, depth {depth}, quota {quota}, flags {flags}")
          n := n + 1
  IO.println s!"PASS OnDisconnect {n} reference cases"
