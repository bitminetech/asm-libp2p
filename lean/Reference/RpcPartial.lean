import Reference.PbNext
import Reference.TopicFind
import Reference.ActionReserve

namespace Libp2p.RpcPartial

abbrev Word := BitVec 64
abbrev Byte := BitVec 8
abbrev word := BitVec.ofNat 64

structure Slice where
  start : Nat := 0
  size : Nat := 0
  deriving Inhabited

structure Fields where
  topic : Slice := {}
  group : Slice := {}
  message : Slice := {}
  metadata : Slice := {}
  deriving Inhabited

/-- The last length-delimited occurrence of a singular field wins. -/
def update (f : Fields) (pos : Nat) (r : PbNext.Response) : Fields :=
  if r.key &&& 7 = 2 then
    let s : Slice := ⟨pos+r.value.toNat, r.length.toNat⟩
    let n := r.key >>> 3
    if n = 1 then {f with topic := s}
    else if n = 2 then {f with group := s}
    else if n = 3 then {f with message := s}
    else if n = 4 then {f with metadata := s}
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
  enabled : Word
  capability : Word
  offset : Nat
  bytes : List UInt8
  table : Nat
  entries : List TopicFind.Entry
  subscriptions : Nat
  topicFlags : Nat → Word
  peerFlags : Nat → Word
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
def flags (q : Request) (i : Word) : Word :=
  if i = -1 then 0 else (q.peerFlags i.toNat >>> 3) &&& 3
def message (q : Request) (f : Fields) (i : Word) : Slice :=
  if i = -1 ∨ q.topicFlags i.toNat &&& 4 = 0 then {} else f.message

def action (q : Request) (f : Fields) : ActionReserve.Request :=
  ⟨q.capacity,q.first,q.count,9+(f.topic.size+7)/8,20⟩

def publish (q : Request) (f : Fields) : Bool :=
  let msg := message q f (index q f)
  decide (f.group.start ≠ 0 ∧ 0 < f.topic.size ∧ f.topic.size ≤ 256 ∧
    (f.metadata.size ≠ 0 ∨ msg.size ≠ 0))

def selected (q : Request) : Option Fields :=
  if q.enabled = 0 ∨ q.capability &&& 64 = 0 then none
  else (fields q).filter (publish q)

def status (q : Request) : Word :=
  match selected q with
  | none => 0
  | some f => ActionReserve.status (action q f)

def storeBytes {M : Type} (put : M → Word → Byte → M) : M → Word → List UInt8 → M
  | m, _, [] => m
  | m, p, b::bs => storeBytes put (put m p b.toBitVec) (p+1) bs

def record {M : Type} (store : M → Word → Word → M) (put : M → Word → Byte → M)
    (a : Word) (q : Request) (f : Fields) (m : M) :=
  let p := ShellEvent.dest a (action q f)
  let i := index q f
  let msg := message q f i
  let m := ActionReserve.appendRecord store a (action q f) m
  let m := store m (p+16) (handle q)
  let m := store m (p+24) (flags q i)
  let m := store m (p+32) (word f.topic.size)
  let m := store m (p+40) (word (q.offset + f.group.start))
  let m := store m (p+48) (word f.group.size)
  let m := store m (p+64) (word f.metadata.size)
  let m := if f.metadata.size = 0 then m else store m (p+56) (word (q.offset + f.metadata.start))
  let m := store m (p+80) (word msg.size)
  let m := if msg.size = 0 then m else store m (p+72) (word (q.offset + msg.start))
  storeBytes put m (p+88) (topic q f)

def reference {M : Type} (store : M → Word → Word → M) (put : M → Word → Byte → M)
    (actions retained : Word) (q : Request) (m : M) :=
  match selected q with
  | none => store m retained 0
  | some f => if ShellEvent.Fits (action q f) then store (record store put actions q f m) retained 1 else m

end Libp2p.RpcPartial
