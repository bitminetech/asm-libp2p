import Reference.ScoreDecay

namespace Libp2p.ScoreDecay

abbrev Store := Nat → Word
abbrev Operation := Word → Word → Word → Word

def write (v : Store) (off : Nat) (x : Word) : Store := fun k => if k = off then x else v k
def applyOne (op : Operation) := applyJob (fun (v : Store) k => v k) write op

def Fits (q : Request) (n : Nat) := n % 8 = 0 ∧ n + 8 ≤ q.extent

inductive Meta (q : Request) : Nat → Word → Prop
  | peers : Meta q 1328 (word q.peers)
  | peerCount : Meta q 1336 (word q.peerCount)
  | topics : Meta q 1344 (word q.topics)
  | topicCount : Meta q 1352 (word q.topicCount)
  | rows : Meta q 1360 (word q.rows)
  | scoring : Meta q 920 q.scoring
  | header (i) (valid : i < q.peerCount) : Meta q (peer q i) (q.peerHeader i)
  | used (j) (valid : j < q.topicCount) : Meta q (topic q j) (q.used j)
  | flags (j) (valid : j < q.topicCount) : Meta q (topic q j + 8) (q.flags j)

inductive Slot (q : Request) : Job → Prop
  | topic (i j) (p : i < q.peerCount) (t : j < q.topicCount)
      (a : Job) (k : a ∈ counters q i j) : Slot q a
  | peer (i) (p : i < q.peerCount) : Slot q (behaviour q i)

inductive Field (q : Request) : Nat → Prop
  | counter {a : Job} (s : Slot q a) : Field q a.counter
  | factor {a : Job} (s : Slot q a) : Field q a.factor
  | threshold : Field q 976

structure Valid (q : Request) : Prop where
  size : q.extent ≤ 2^64
  peers : q.peerCount < 2^64
  topics : q.topicCount < 2^64
  peerEnd : q.peers + q.peerCount * 184 ≤ q.extent
  topicEnd : q.topics + q.topicCount * 456 ≤ q.extent
  rowEnd : q.rows + q.peerCount * q.topicCount * 64 ≤ q.extent
  control : ∀ {n v}, Meta q n v → Fits q n
  scores : ∀ {n}, Field q n → Fits q n
  apart : ∀ {a}, Slot q a → a.counter ≠ a.factor ∧ a.counter ≠ 976
  fixed : ∀ {a n v}, Slot q a → Meta q n v → n ≠ a.counter

structure Snapshot (q : Request) (v read : Store) : Prop where
  control : ∀ {n x}, Meta q n x → read n = x
  field : ∀ {n}, Field q n → read n = v n

inductive Spot where
  | entry | done
  | outer (i : Nat)
  | inner (i j : Nat)
  | first (i j : Nat)
  | mesh (i j : Nat)
  | fail (i j : Nat)
  | invalid (i j : Nat)
  | next (i j : Nat)
  | after (i : Nat)
  | advance (i : Nat)

inductive Edge where
  | start
  | exit
  | unused (i : Nat)
  | live (i : Nat)
  | absent (i j : Nat)
  | unscored (i j : Nat)
  | disabled (i j : Nat)
  | enabled (i j : Nat)
  | p2 (i j : Nat)
  | p3 (i j : Nat)
  | p3b (i j : Nat)
  | p4 (i j : Nat)
  | more (i j : Nat)
  | p7 (i : Nat)
  | jump (i : Nat)
  | bump (i : Nat)

def Edge.src (q : Request) : Edge → Spot
  | .start => .entry
  | .exit => .outer q.peerCount
  | .unused i => .outer i
  | .live i => .outer i
  | .absent i j => .inner i j
  | .unscored i j => .inner i j
  | .disabled i j => .inner i j
  | .enabled i j => .inner i j
  | .p2 i j => .first i j
  | .p3 i j => .mesh i j
  | .p3b i j => .fail i j
  | .p4 i j => .invalid i j
  | .more i j => .next i j
  | .p7 i => .inner i q.topicCount
  | .jump i => .after i
  | .bump i => .advance i

def Edge.dst (_q : Request) : Edge → Spot
  | .start => .outer 0
  | .exit => .done
  | .unused i => .advance i
  | .live i => .inner i 0
  | .absent i j => .next i j
  | .unscored i j => .next i j
  | .disabled i j => .next i j
  | .enabled i j => .first i j
  | .p2 i j => .mesh i j
  | .p3 i j => .fail i j
  | .p3b i j => .invalid i j
  | .p4 i j => .next i j
  | .more i j => .inner i (j+1)
  | .p7 i => .after i
  | .jump i => .advance i
  | .bump i => .outer (i+1)

def Edge.ok (q : Request) : Edge → Prop
  | .start => True
  | .exit => True
  | .unused i => i < q.peerCount ∧ q.peerHeader i >>> 32 = 0
  | .live i => i < q.peerCount ∧ q.peerHeader i >>> 32 ≠ 0
  | .absent i j => i < q.peerCount ∧ j < q.topicCount ∧ q.used j = 0
  | .unscored i j => i < q.peerCount ∧ j < q.topicCount ∧ q.used j ≠ 0 ∧ q.flags j &&& 2 = 0
  | .disabled i j => i < q.peerCount ∧ j < q.topicCount ∧ q.used j ≠ 0 ∧ q.flags j &&& 2 ≠ 0 ∧ q.scoring = 0
  | .enabled i j => i < q.peerCount ∧ j < q.topicCount ∧ Params.active (q.used j) (q.flags j) q.scoring
  | .p2 i j => i < q.peerCount ∧ j < q.topicCount
  | .p3 i j => i < q.peerCount ∧ j < q.topicCount
  | .p3b i j => i < q.peerCount ∧ j < q.topicCount
  | .p4 i j => i < q.peerCount ∧ j < q.topicCount
  | .more i j => i < q.peerCount ∧ j < q.topicCount
  | .p7 i => i < q.peerCount
  | .jump i => i < q.peerCount
  | .bump i => i < q.peerCount

def Edge.work (q : Request) : Edge → List Job
  | .p2 i j => [⟨row q i j + 24,topic q j + 360⟩]
  | .p3 i j => [⟨row q i j + 32,topic q j + 384⟩]
  | .p3b i j => [⟨row q i j + 40,topic q j + 432⟩]
  | .p4 i j => [⟨row q i j + 48,topic q j + 448⟩]
  | .p7 i => [behaviour q i]
  | _ => []

def Edge.update (q : Request) (op : Operation) (e : Edge) (v : Store) : Store :=
  (e.work q).foldl (applyOne op) v

def batch (q : Request) (i j : Nat) : List Edge :=
  if q.used j = 0 then [.absent i j]
  else if q.flags j &&& 2 = 0 then [.unscored i j]
  else if q.scoring = 0 then [.disabled i j]
  else [.enabled i j,.p2 i j,.p3 i j,.p3b i j,.p4 i j]

def topicLoop (q : Request) (i j : Nat) : Nat → List Edge
  | 0 => [.p7 i,.jump i]
  | n+1 => batch q i j ++ .more i j :: topicLoop q i (j+1) n

def peerLoop (q : Request) (i : Nat) : Nat → List Edge
  | 0 => [.exit]
  | n+1 =>
    (if q.peerHeader i >>> 32 = 0 then [.unused i] else .live i :: topicLoop q i 0 q.topicCount) ++
    .bump i :: peerLoop q (i+1) n

def route (q : Request) := Edge.start :: peerLoop q 0 q.peerCount

def budget (q : Request) := 2 + q.peerCount * (4 + q.topicCount * 6)

def Chain {S : Type} (q : Request) (op : Operation)
    (piece : Edge → Store → S → S → Prop) (v : Store) (s t : S) : List Edge → Prop
  | [] => s = t
  | e::es => ∃ u, piece e v s u ∧ Chain q op piece (e.update q op v) u t es

end Libp2p.ScoreDecay
