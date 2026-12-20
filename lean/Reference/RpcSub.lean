import Reference.PbNext
import Reference.RpcSubTypes
import Reference.TopicGet
import Reference.PeerTopic
import Reference.MeshRemove
import Reference.TopicTidy

namespace Libp2p.RpcSub

structure Slice where
  start : Nat := 0
  size : Nat := 0
  deriving Inhabited

structure Fields where
  topic : Slice := {}
  subscribe : Word := 0
  partialFlags : Word := 0
  deriving Inhabited

/-- Singular topic and subscription fields use the last well-typed value.
    The two partial-message capabilities accumulate, and requests imply support. -/
def update (f : Fields) (pos : Nat) (r : PbNext.Response) : Fields :=
  let n := r.key >>> 3
  let w := r.key &&& 7
  if n = 2 then
    if w = 2 then {f with topic := ⟨pos+r.value.toNat, r.length.toNat⟩} else f
  else if w = 0 then
    if n = 1 then {f with subscribe := if r.value = 0 then 0 else 1}
    else if r.value = 0 then f
    else if n = 3 then {f with partialFlags := 24}
    else if n = 4 then {f with partialFlags := f.partialFlags ||| 16}
    else f
  else f

def field (offset : Nat) (bytes : List UInt8) (pos : Nat) : PbNext.Request :=
  ⟨(offset+pos)%8, bytes.drop pos⟩

def parse (offset : Nat) (bytes : List UInt8) : Nat → Nat → Fields → Option Fields
  | 0, _, _ => none
  | fuel+1, pos, f =>
    let r := PbNext.reference (field offset bytes pos)
    if r.found = 0 then some f
    else if r.found = 1 then parse offset bytes fuel (pos+r.next.toNat) (update f pos r)
    else none

structure Request where
  extent : Nat
  peer : Nat
  peers : Nat
  generation : Word
  offset : Nat
  bytes : List UInt8
  table : Nat
  entries : List TopicFind.Entry
  subscriptions : Nat
  membership : Nat → MeshRemove.Request
  fanout : Nat → Word
  subscribers : Nat → Word
  capacity : Nat
  first : Nat
  count : Nat

def fields (q : Request) := parse q.offset q.bytes (q.bytes.length+1) 0 {}
def handle (q : Request) := (q.generation <<< 32) ||| word q.peer
def topic (q : Request) (f : Fields) := (q.bytes.drop f.topic.start).take f.topic.size
def query (q : Request) (f : Fields) : TopicFind.Request :=
  let name := topic q f
  let data := name ++ List.replicate (256-name.length) (0 : UInt8)
  ⟨q.extent,q.table,q.entries,⟨data.toArray⟩,name.length,by simp [ByteArray.size,data]⟩

def index (q : Request) (f : Fields) := TopicFind.reference (query q f)
def choose (q : Request) (f : Fields) : Option Nat :=
  if index q f = -1 then
    if f.subscribe = 0 then none else TopicGet.free 0 q.entries
  else some (index q f).toNat

def notification (q : Request) (f : Fields) : PeerTopic.Request :=
  ⟨q.capacity, q.first, q.count, q.peer, q.generation.setWidth 32, f.subscribe,
    (topic q f).map UInt8.toBitVec⟩

def member (q : Request) (i : Nat) := (q.membership i).departure.member

def retained (q : Request) (f : Fields) (i : Nat) : Word :=
  (member q i &&& (-25)) ||| f.partialFlags ||| 1

def selected (q : Request) : Option (Fields × Nat) := do
  let f ← fields q
  if f.topic.size = 0 ∨ 256 < f.topic.size then none else
    let i ← choose q f
    return (f,i)

def status (q : Request) : Word :=
  match selected q with
  | none => 0
  | some (f,i) => if member q i &&& 1 = f.subscribe then 0
    else PeerTopic.status (notification q f)

def storeBytes {M : Type} (put : M → Word → Byte → M) : M → Word → List UInt8 → M
  | m, _, [] => m
  | m, p, b::bs => storeBytes put (put m p b.toBitVec) (p+1) bs

def zeroWords {M : Type} (store : M → Word → Word → M) (m : M) (p : Word) : Nat → M
  | 0 => m
  | n+1 => zeroWords store (store m p 0) (p+8) n

def install {M : Type} (store : M → Word → Word → M) (put : M → Word → Byte → M)
    (row : Word) (q : Request) (f : Fields) (m : M) :=
  let m := store (store m row 1) (row+8) 0
  let m := store (store m (row+16) (word f.topic.size)) (row+24) (Hash.digest (topic q f))
  storeBytes put (zeroWords store m (row+32) 53) (row+32) (topic q f)

def join {M : Type} (store : M → Word → Word → M) (put : M → Word → Byte → M)
    (cell row : Word) (q : Request) (f : Fields) (i : Nat) (m : M) :=
  let (m,n) := if index q f = -1 then (install store put row q f m, (0 : Word))
    else (m,q.subscribers i)
  store (store m (row+312) (n+1)) cell (retained q f i)

def leave {M : Type} (profile : MeshRemove.Profile) (store : M → Word → Word → M)
    (cell row : Word) (q : Request) (i : Nat) (m : M) :=
  let r := q.membership i
  let (m,flags,mesh) := if member q i &&& 2 = 0 then (m,member q i,r.mesh)
    else (MeshRemove.update profile r store cell row m, MeshRemove.remaining r, r.mesh-1)
  let fanout := q.fanout i - ((flags >>> 2) &&& 1)
  let peers := q.subscribers i - 1
  let m := store (store (store m (row+296) fanout) cell (flags &&& (-32))) (row+312) peers
  if TopicTidy.releases r.departure.flags peers mesh fanout then store m row 0 else m

def change {M : Type} (profile : MeshRemove.Profile) (store : M → Word → Word → M)
    (put : M → Word → Byte → M) (state actions : Word) (q : Request) (f : Fields)
    (i : Nat) (m : M) :=
  let row := state + word (q.table + i*456)
  let cell := state + word (q.subscriptions + (q.peer*q.entries.length+i)*64)
  if member q i &&& 1 = f.subscribe then
    if f.subscribe = 0 then m else store m cell (retained q f i)
  else
    let event := notification q f
    if PeerTopic.fits event then
      let m := PeerTopic.reference put store actions event m
      if f.subscribe = 0 then leave profile store cell row q i m
      else join store put cell row q f i m
    else m

def reference {M : Type} (profile : MeshRemove.Profile) (store : M → Word → Word → M)
    (put : M → Word → Byte → M) (state actions : Word) (q : Request) (m : M) :=
  match selected q with
  | none => m
  | some (f,i) => change profile store put state actions q f i m

end Libp2p.RpcSub
