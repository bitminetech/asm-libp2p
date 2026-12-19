import Reference.MuxError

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

private def sample (mode depth quota limit flags : Nat) : Bool := Id.run do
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
  let extra : Word := (if flags &&& 1 != 0 then 1024 else 0) + (if retain then 512 else 0)
  let q : Request := ⟨2048,0,[⟨BitVec.ofNat 32 (1+quota%6),-1⟩,⟨if mode == 3 || mode ≥ 5 then 6 else 4,1⟩],
    streams.reverse,8192,if mode < 3 then -1 else 1,if mode == 3 then 1 else 0,23,
    ⟨remote,123,456,6⟩,extra + (if mode == 1 then 1 else if mode == 2 then 257 else 0),
    0x76543210abcdefab,word (0x1234abcd+flags),now,capacity,24,used,restart remote,down,heap held⟩
  let (status,m) := reference effects 0 actions q [(actions+16,word start)]
  let next := actions + word (24+used)
  let size := if mode == 1 then 32 else if mode == 4 then 80 else 0
  let fits := 24 + used + size ≤ capacity && size != 0
  unless status == 0 && fields.all (fun (p,v) => read m p == some v) &&
      read m (actions+16) == some (word (used + if fits then size else 0)) &&
      read m next == (if fits then some (word size) else none) do return false
  unless [128,136,152,1624].all (fun i => read m (2048+i) == some 0) &&
      read m 1976 == (if held then some 65472 else none) &&
      read m 2064 == (if mode < 3 then none else some (-1)) do return false
  let count := used + if fits then size else 0
  let gen := if flags &&& 2 != 0 then 0xffffffff else 9
  let phase := if mode == 7 then 0 else if mode == 8 then 7 else if mode == 9 then 0xffffffff else 1+quota%6
  let head := word (phase*2^32+gen)
  let pick : ConnHandle.Selection 139264 :=
    ⟨⟨.connection,2048,2⟩,rfl,⟨by decide,by decide,by decide,by decide⟩,0,by decide,by decide⟩
  let tag := ConnHandle.expected pick (word gen |>.setWidth 32)
  let send : ConnSendClose.Request := ⟨if mode == 1 then q.flags ||| 256 else q.flags,capacity,24,count,tag⟩
  let close : ConnClose.Request := ⟨139264,pick,head,q,send,capacity⟩
  let init := [(2048,head),(actions+16,word start)]
  let (rc,after) := MuxError.reference (ConnClose.reference (fun r l => (reference effects 0 actions r l).2)
    (fun v l => store l 2048 v) (ConnSendClose.reference store 2048 actions)) close init
  if mode ≥ 7 then return rc == 0 && after == init
  if mode == 1 && fits && read after (next+24) != some 7 then return false
  let out := actions + word (24+count)
  let emit := flags &&& 1 == 0 && 24 + count + 24 ≤ capacity
  let pending := if emit then send.flags &&& 0xfffffffffffffdff else send.flags ||| 512
  return rc == 0 && read after 2048 == some (word (7*2^32+gen)) &&
    read after 2056 == some pending &&
    read after (actions+16) == some (word (count + if emit then 24 else 0)) &&
    fields.all (fun (p,v) => read after p == some v) &&
    (!emit || (read after out == some 24 && read after (out+8) == some 5 &&
      read after (out+16) == some (word (gen*2^32))))

def main : IO Unit := do
  let mut n := 0
  let limits := #[0,23,24,31,32,56,79,80,112,192]
  for mode in [:10] do
    for depth in [:if mode < 5 then 5 else 1] do
      for quota in [:limits.size] do
        for flags in [:16] do
          unless sample mode depth quota limits[quota]! flags do
            throw (IO.userError s!"failed mode {mode}, depth {depth}, quota {quota}, flags {flags}")
          n := n + 1
  IO.println s!"PASS MuxError {n} reference cases"
