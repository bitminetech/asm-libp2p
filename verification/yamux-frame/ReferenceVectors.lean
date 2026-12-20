import Reference.YamuxFrame

namespace Failure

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

def sample (mode depth quota limit flags : Nat) : Bool := Id.run do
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
  let bad := [255,65280,0,768][flags%4]!
  let fin : MuxEndFrame.Request := ⟨139264,2048,0,0,0,⟨stream 0 1,3,⟨capacity,24,0,0,7⟩⟩⟩
  let frame : YamuxFrame.Request := ⟨word bad,0,close,⟨(restart 0).1.1,[],1,0,0,0⟩,fin,0,0,0,0,0⟩
  let fail := fun r l => (MuxError.reference (ConnClose.reference
    (fun req m => (reference effects 0 actions req m).2) (fun v m => store m 2048 v)
    (ConnSendClose.reference store 2048 actions)) r l).2
  let (rc,after) := YamuxFrame.reference ⟨store,fun _ _ => [],fun _ _ => [],fail⟩ 0 frame init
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

def check : IO Unit := do
  let mut n := 0
  let limits := #[0,23,24,31,32,56,79,80,112,192]
  for mode in [:10] do
    for depth in [:if mode < 5 then 5 else 1] do
      for quota in [:limits.size] do
        for flags in [:16] do
          unless sample mode depth quota limits[quota]! flags do
            throw (IO.userError s!"failed mode {mode}, depth {depth}, quota {quota}, flags {flags}")
          n := n + 1
  IO.println s!"PASS YamuxFrame invalid headers and GO_AWAY {n} reference cases"

def idle : ConnClose.Request :=
  let now : Word := 91
  let capacity := 24
  let used := 0
  let mode := 0
  let flags := 0
  let retain := false
  let quota := 0
  let held := false
  let down : PeerDown.Request := ⟨⟨1,now,if retain then 1 else 0,10304,9216,12288,139264,
    [],[]⟩,8376,27,100,[239,205,171,137],capacity,used⟩
  let remote : Word := if mode == 6 then 1025 else 1024
  let extra : Word := (if flags &&& 1 != 0 then 1024 else 0) + (if retain then 512 else 0)
  let q : Request := ⟨2048,0,[⟨BitVec.ofNat 32 (1+quota%6),-1⟩,⟨if mode == 3 || mode ≥ 5 then 6 else 4,1⟩],
    [],8192,if mode < 3 then -1 else 1,if mode == 3 then 1 else 0,23,
    ⟨remote,123,456,6⟩,extra + (if mode == 1 then 1 else if mode == 2 then 257 else 0),
    0x76543210abcdefab,word (0x1234abcd+flags),now,capacity,24,used,restart remote,down,heap held⟩
  let pick : ConnHandle.Selection 139264 :=
    ⟨⟨.connection,2048,2⟩,rfl,⟨by decide,by decide,by decide,by decide⟩,0,by decide,by decide⟩
  ⟨139264,pick,4294967296,q,⟨0,capacity,24,0,0⟩,capacity⟩

def net (n : Nat) : Word :=
  word ((n%256)*16777216+(n/256%256)*65536+(n/65536%256)*256+n/16777216%256)

def pingTest (count bit value : Nat) : Bool := Id.run do
  let fin : MuxEndFrame.Request := ⟨139264,2048,0,0,0,⟨stream 0 1,3,⟨24,24,0,0,7⟩⟩⟩
  let frame : YamuxFrame.Request := ⟨word (512+8388608+bit*16777216),net value,idle,⟨(restart 0).1.1,[],1,0,0,0⟩,
    fin,0,0,word count,0x5a5a5a5a5a5a5a5a,0x5a5a5a5a5a5a5a5a⟩
  let (rc,out) := YamuxFrame.reference ⟨store,fun _ _ => [],fun _ _ => [],fun _ _ => []⟩ 0 frame []
  unless rc == 0 && YamuxFrame.flags frame == word (32768+bit) && YamuxFrame.amount frame == word value do return false
  if count ≥ 4 || bit == 0 then return out.isEmpty
  let pair := if count%2 == 0 then 0x5a5a5a5a00000000+value else 0x5a5a5a5a+value*4294967296
  return out == [(3544,word (count+1)),(word (3552+8*(count/2)),word pair)]

def opening (vacancy count id : Nat) : Bool := Id.run do
  let heads := (List.range 4).map fun i => if i == vacancy then (0xffffffff : Word) else 0x1ffffffff
  let table : StreamNew.Request := ⟨⟨6144,45,heads⟩,139264,2048,0,0,-1,-1,word id,0⟩
  let fin : MuxEndFrame.Request := ⟨139264,2048,0,0,0,⟨stream 0 1,3,⟨24,24,0,0,7⟩⟩⟩
  let frame : YamuxFrame.Request := ⟨(net id <<< 32)+16777216,net 262144,idle,⟨table,[],0,0,0,word count⟩,
    fin,0,262144,0,0,0⟩
  let choose := YamuxStream.reference store (fun m p w => store m p (w.setWidth 64)) 0 196608
  let (rc,out) := YamuxFrame.reference ⟨store,choose,fun _ _ => [],fun _ _ => []⟩ 0 frame []
  unless rc == 0 && read out 3520 == some 262144 && read out 3512 == some (if vacancy == 4 then -1 else word vacancy) &&
      read out 3528 == some 1 && YamuxFrame.wire frame == word id do return false
  if vacancy == 4 then
    return read out 196608 == some 0 && read out 3680 == (if count < 6 then some (word (count+1)) else none) &&
      read out (3688+word (4*count)) == (if count < 6 then some (word id) else none)
  let p := word (6144+vacancy*368)
  return read out 196608 == some p && read out p == some 4294967296 && read out (p+16) == some (word id) &&
    read out 3568 == some (word vacancy) && read out 3576 == some 1 && read out 3584 == some 1 && read out (p+24) == some 4 && read out 3680 == none

end Failure



open Libp2p.MuxEndFrame

private def node (i : Nat) (live : Bool := true) : Libp2p.HeapFree.Request :=
  let old := if i = 0 then none else some (128*(i-1))
  ⟨8192,16,65536-64*i,if live then some ⟨128*i,6⟩ else none,
    fun pos => if pos/128 < i && pos%128 == 0 then 0x100000006 else 6,
    fun pos => if pos ≥ 128 then some (pos-128) else none,
    fun _ => none,fun k => if k = 6 then old else none⟩

private def sample (links depth owned kind bits mask space used : Nat) : Bool := Id.run do
  let rpc := owned % 2
  let count := depth + rpc + owned/2
  let queue := (List.range depth).map fun i => node i
  let tail := if depth = 0 then -1 else word (8192 + 128*(depth-1) + 16)
  let flags := 2^63 + mask%2 + mask/2%2*128 + mask/4%2*16 + mask/8%2*64
  let q : Libp2p.StreamFree.Request := ⟨⟨node 0,queue,4464,word flags⟩,node depth (rpc == 1),
    node (depth+rpc) (owned ≥ 2),2048,0,4096,4,5632,2,word (kind%4),if kind < 4 then 1 else -1,
    if links%2 = 1 then 0 else -1,if links ≥ 2 then 2 else -1,tail,word (depth*16),0xffffffff,
    word (1+links%2+links/2),if bits.testBit 0 then 1 else -1,-1,
    if bits.testBit 2 then 1 else 2,if bits.testBit 3 then 1 else -1,-1⟩
  let write := fun (m : List (Nat × Word)) (a v : Word) => (a.toNat,v)::m
  let req : Libp2p.StreamKill.Request := ⟨q,if mask ≥ 16 then 3 else 1,
    ⟨24+used+space,24,used,0xfedcba9876543210,7⟩⟩
  let release := Libp2p.StreamFree.reference write (fun m _ => m) id id 0 q
  let flag := 4*((depth+kind+space+used/8)%4)
  let window := (depth+kind+mask+used/8)%2
  let len := if (depth+mask+space+used/8)%3 == 0 then 0xfedcba98 else 0
  let miss := mask%7 == 0
  let input : Request := ⟨73728,2048,1,1,word flag,req⟩
  let table : Libp2p.StreamNew.Request := ⟨⟨4096,45,[1,1,1,1]⟩,73728,2048,0,q.live,-1,1,123,0⟩
  let entries : List Libp2p.MuxFind.Entry :=
    (if links%2 == 1 then [⟨0,126,0⟩] else []) ++
    [⟨1,if miss then 122 else 123,word flags⟩] ++ (if links ≥ 2 then [⟨2,127,0⟩] else [])
  let header : Libp2p.YamuxFrame.Request :=
    ⟨word (window*256+flag*16777216)+(Failure.net 123 <<< 32), Failure.net len,Failure.idle,
     ⟨table,entries,1,0,0,0⟩,input,-5,0xffffffff,0,0,0⟩
  let finish := fun r => reference write (Libp2p.StreamKill.reference write release 80000 req) 0 80000 r
  let (rc,out) := Libp2p.YamuxFrame.reference ⟨write,fun _ m => m,finish,fun _ _ => []⟩ 0 header []
  unless rc == 0 && out.lookup 3528 == some (word flag) &&
      out.lookup 3512 == some (if miss || len == 0 || window == 1 then -1 else 1) do return false
  let base : List (Nat × Word) := [(3512,if miss then -1 else 1),(3528,word flag)]
  let pending := if window == 0 then (3520,word len)::base else if miss then base else (4528,word len - 5)::base
  if miss || (window == 0 && len != 0) then return out == pending
  let cleared : List (Nat × Word) := (3512,-1)::pending
  if flag == 0 then return out == cleared
  if flag == 4 then
    let notify := kind%4 == 3 && mask.testBit 1
    if mask.testBit 3 || (notify && space < 24) then return out == cleared
    let changed := flags ||| 64 ||| (if mask.testBit 2 then 256 else 0) ||| (if kind%4 < 2 then 8 else 0)
    let dst := 80024+used
    let writes := if notify then [(dst+16,0xffffffff00000001),(dst+8,14),(dst,24),(80016,word (used+24))] else []
    return out == (4488,word changed)::(writes ++ cleared)
  let pos := 80024+used
  let action := out.filter fun w => 80000 ≤ w.1
  if kind%4 == 3 && mask.testBit 1 && mask/4%4 != 3 && space ≥ 24 then
    unless action == [(pos+16,0xffffffff00000001),(pos+8,15),(pos,24),(80016,word (used+24))] do
      return false
  else if kind%4 == 0 && mask.testBit 0 && mask ≥ 16 && space ≥ 32 then
    unless action == [(pos+16,0xfedcba9876543210),(pos+8,12),(pos,32),(80016,word (used+32)),
        (pos+24,7)] do return false
  else unless action.isEmpty do return false
  let read := fun (a : Nat) => out.lookup a
  unless read 4464 == some 0xffffffff && read 4488 == some q.reset.flags &&
      read 4560 == some tail && read 4568 == some q.bytes &&
      read (if links%2 = 1 then 4208 else 3568) == some q.next &&
      read 4952 == (if links ≥ 2 then some q.prev else none) &&
      read 3576 == some (q.live-1) && read 3592 == some (-1) &&
      read 3512 == some (-1) do return false
  if depth > 0 && read 4552 != some (-1) then return false
  if kind == 1 || kind == 2 then
    unless read 5896 == some (if bits.testBit 2 then -1 else 2) &&
        read 5904 == some (-1) && read 5888 == some (if bits.testBit 2 then ~~~14 else -1) do
      return false
  else if (read 5896).isSome || (read 5904).isSome || (read 5888).isSome then return false
  if count == 0 then return (read 1976).isNone && (read 1640).isNone
  unless read 1976 == some (word (65536-64*count)) &&
      read 1640 == some (word (128*(count-1))) do return false
  for n in [:count] do
    let a := 8192+128*n
    unless read a == some 0x100000006 &&
        read (a+8) == some (if n = 0 then -1 else word (128*(n-1))) &&
        read (a+16) == some (if n+1 = count then -1 else word (128*(n+1))) do return false
  return true

def main : IO Unit := do
  Failure.check
  let mut count := 0
  for n in [:7] do
    for bit in [:2] do
      for value in [0,0x81234567,0xffffffff] do
        unless Failure.pingTest n bit value do throw (IO.userError s!"ping {n} {bit} {value}")
        count := count + 1
  for v in [:5] do
    for n in [:7] do
      for id in [1,4294967295] do
        unless Failure.opening v n id do throw (IO.userError s!"create {v} {n} {id}")
        count := count + 1
  for d in [:5] do
    for k in [:8] do
      for mask in [:32] do
        for i in [:6] do
          let space := [0,23,24,31,32,64][i]!
          for used in [0,24] do
            unless sample ((d+i)%4) d (mask%4) k (mask%16) mask space used do
              throw <| IO.userError s!"YamuxFrame mismatch {d} {k} {mask} {space} {used}"
            count := count+1
  IO.println s!"YamuxFrame Lean reference passed {count} cases"
