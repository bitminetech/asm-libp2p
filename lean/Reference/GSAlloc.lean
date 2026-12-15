import Reference.HeapFree
namespace Libp2p.GSAlloc

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev link := HeapFree.link
abbrev nilLink := HeapFree.nilLink
abbrev freeTag := HeapFree.freeTag
abbrev head := HeapFree.head
abbrev usage := HeapFree.usage

structure Request where
  start : Nat
  top : Nat
  used : Nat
  bytes : Nat
  first : Nat → Option Nat
  next : Nat → Option Nat

def Request.capacity (q : Request) := 2^q.top
def Request.extent (q : Request) := q.start + q.capacity
def payload (q : Request) (pos : Nat) := q.start + pos + 16
def fits (q : Request) (k : Nat) := q.bytes + 40 ≤ 2^k
instance (q : Request) (k : Nat) : Decidable (fits q k) := by unfold fits; infer_instance

/-- Each step describes one allocator decision or one metadata update. -/
inductive Action where
  | start
  | grow (k : Nat)
  | ready (k : Nat)
  | tooLarge
  | advance (k : Nat)
  | exhausted (k : Nat)
  | take (k pos : Nat)
  | init (pos : Nat)
  | split (k pos : Nat)
  | finish (k pos : Nat)
  deriving DecidableEq

/-- Split a larger block downward, keeping the lower half each time. -/
def divide (target pos : Nat) : Nat → List Action
  | 0 => [.finish target pos]
  | n+1 => .split (target+n) pos :: divide target pos n

/-- Pick the first nonempty free list at or above the requested order. -/
def search (q : Request) (target k : Nat) : Nat → List Action
  | 0 => match q.first k with
    | some pos => .take k pos :: .init pos :: divide target pos (k-target)
    | none => [.exhausted k]
  | n+1 => match q.first k with
    | some pos => .take k pos :: .init pos :: divide target pos (k-target)
    | none => .advance k :: search q target (k+1) n

def choose (q : Request) (k : Nat) : Nat → List Action
  | 0 => [.tooLarge]
  | n+1 => if fits q k then .ready k :: search q k k n
    else .grow k :: choose q (k+1) n

def plan (q : Request) := Action.start :: choose q 6 (q.top+1-6)

/-- A missing state offset denotes the caller's separate result word. -/
abbrev Edit := Option Nat × Word

def edits (q : Request) : Action → List Edit
  | .tooLarge | .exhausted _ => [(none,0)]
  | .take k pos =>
    [(none,word (payload q pos)),(some (head k),link (q.next pos))] ++
    (q.next pos).elim [] (fun x => [(some (q.start+x+16),nilLink)])
  | .init pos =>
    [(some (q.start+pos+16),nilLink),(some (q.start+pos+24),word q.bytes),
      (some (q.start+pos+32),0)]
  | .split k pos =>
    let upper := pos + 2^k
    [(some (head k),word upper),(some (q.start+upper),freeTag k),
      (some (q.start+upper+8),nilLink),(some (q.start+upper+16),nilLink)]
  | .finish k pos =>
    [(some (q.start+pos),word k),(some usage,word (q.used+2^k))]
  | _ => []

def reference (q : Request) := (plan q).flatMap (edits q)

def applyEdits {M : Type} (write : M → Word → Word → M) (base out : Word) (m : M) (xs : List Edit) :=
  xs.foldl (fun n x => write n (x.1.elim out (fun i => base+word i)) x.2) m

def expected {M : Type} (write : M → Word → Word → M) (base out : Word) (q : Request) (m : M) :=
  applyEdits write base out m (reference q)

end Libp2p.GSAlloc
