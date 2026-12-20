import Reference.PbNext
import Reference.RpcMsgTypes
import Reference.TopicFind
import Reference.AllocSlot
import Reference.HeapAlloc
import Reference.ScoreInvalid
import Reference.ShellEvent

namespace Libp2p.RpcMsg

structure Slice where
  start : Nat := 0
  size : Nat := 0
  deriving Inhabited

structure Fields where
  topic : Slice := {}
  payload : Slice := {}
  signing : Word := 0
  deriving Inhabited

/-- Keep the last length-delimited data and topic. Any signing field violates StrictNoSign. -/
def update (f : Fields) (pos : Nat) (r : PbNext.Response) : Fields :=
  let n := r.key >>> 3
  let w := r.key &&& 7
  if n = 4 then
    if w = 2 then {f with topic := ⟨pos+r.value.toNat, r.length.toNat⟩} else f
  else if n = 2 then
    if w = 2 then {f with payload := ⟨pos+r.value.toNat, r.length.toNat⟩} else f
  else if 7 ≤ n then f else {f with signing := 1}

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
  peerCount : Nat
  topicFlags : Nat → Word
  invalidCount : Nat → Word
  scoring : Word
  limit : Word
  pending : Nat
  heads : List Word
  heap : HeapAlloc.Request
  now : Word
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
def payload (q : Request) (f : Fields) := (q.bytes.drop f.payload.start).take f.payload.size

def score (q : Request) (i : Nat) : ScoreInvalid.Request :=
  ⟨q.extent, q.entries.length, q.peerCount, q.table, q.subscriptions, q.peer, i,
    q.scoring, 1, q.topicFlags i, q.invalidCount i⟩

def messageHeap (q : Request) (f : Fields) : HeapAlloc.Request :=
  {q.heap with bytes := f.payload.size}

def slot (q : Request) (i : Nat) := word (q.pending + i*96)
def free (i : Nat) : List Word → Option (Nat × Word)
  | [] => none
  | h :: hs => if h >>> 32 = 0 then some (i,h) else free (i+1) hs

def size (f : Fields) := 56 + (f.topic.size+7)/8*8
def fits (q : Request) (f : Fields) := size f ≤ q.capacity - (q.first+q.count)
instance (q : Request) (f : Fields) : Decidable (fits q f) := by unfold fits; infer_instance

def selected (q : Request) : Option Fields := do
  let f ← fields q
  if f.topic.size = 0 ∨ 256 < f.topic.size then none else
    if index q f = -1 then none else
      if q.topicFlags (index q f).toNat &&& 1 = 0 then none else some f

def invalid (q : Request) (f : Fields) := f.signing ≠ 0 ∨ ¬word f.payload.size ≤ q.limit
instance (q : Request) (f : Fields) : Decidable (invalid q f) := by unfold invalid; infer_instance

def status (q : Request) : Word :=
  match selected q with
  | none => 0
  | some f => if invalid q f then 0 else
    match free 0 q.heads with
    | none => 0
    | some _ => if fits q f then 0 else 1

def storeBytes {M : Type} (put : M → Word → Byte → M) : M → Word → List UInt8 → M
  | m, _, [] => m
  | m, p, b::bs => storeBytes put (put m p b.toBitVec) (p+1) bs


def pendingHandle (i : Nat) (h : Word) := ((h+1) <<< 32) ||| word i
def pendingHeader (i : Nat) (h : Word) := (pendingHandle i h >>> 32) ||| (1 <<< 32)

def publish {M : Type} (store : M → Word → Word → M) (put : M → Word → Byte → M)
    (state actions : Word) (q : Request) (f : Fields) (i : Nat) (h off : Word) (m : M) :=
  let m := storeBytes put m (state+off) (payload q f)
  let p := state + slot q i
  let m := store (store m p (pendingHeader i h)) (p+8) (word q.peer)
  let m := store (store m (p+16) (index q f)) (p+24) off
  let m := store (store m (p+32) (word f.payload.size)) (p+40) q.now
  let m := store (store (store m (p+48) 0) (p+56) 0) (p+64) 0
  let m := store (store (store m (p+72) 0) (p+80) 0) (p+88) 0
  let d := actions + word (q.first+q.count)
  let m := store m (actions+16) (word (q.count+size f))
  let m := store (store m d (word (size f))) (d+8) 16
  let m := store (store m (d+16) (pendingHandle i h)) (d+24) (handle q)
  let m := store (store m (d+32) off) (d+40) (word f.payload.size)
  let m := store (store m (d+48) (word f.topic.size)) (d+word (size f)-8) 0
  storeBytes put m (d+56) (topic q f)

def heapResult (q : HeapAlloc.Request) :=
  (HeapAlloc.reference q).foldl (fun r e => if e.1.isNone then e.2 else r) (0 : Word)

def allocate {M : Type} (store : M → Word → Word → M) (state : Word)
    (q : HeapAlloc.Request) (m : M) :=
  (HeapAlloc.reference q).foldl (fun n e =>
    e.1.elim n (fun x => store n (state+word x) e.2)) m

def reference {M : Type} (profile : BehaviourPenalty.Profile) (store : M → Word → Word → M)
    (put : M → Word → Byte → M) (state actions : Word) (q : Request) (m : M) :=
  match selected q with
  | none => m
  | some f =>
    if invalid q f then ScoreInvalid.reference profile store state (score q (index q f).toNat) m
    else match free 0 q.heads with
    | none => m
    | some (i,h) =>
      if fits q f then
        let heap := messageHeap q f
        let off := heapResult heap
        let m := allocate store state heap m
        if off = 0 then m else publish store put state actions q f i h off m
      else m

end Libp2p.RpcMsg
