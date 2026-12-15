import Reference.TopicFind

namespace Libp2p.TopicGet

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Request := TopicFind.Request
abbrev Entry := TopicFind.Entry
abbrev record := TopicFind.record
abbrev sentinel := TopicFind.sentinel
abbrev search := TopicFind.reference

def free (i : Nat) : List Entry → Option Nat
  | [] => none
  | e :: es => if e.used then free (i+1) es else some i

def slot (q : Request) :=
  if search q = sentinel then free 0 q.entries else none

def index (q : Request) (choice : Option Nat) : Word :=
  (choice.map word).getD (search q)

def displacement (i : Nat) := word (i*8)

/-- Serialize the validated name including its cached tag. All unused bytes are zero. -/
def keyWord (q : Request) (i : Nat) : Word :=
  if i = 0 then word q.raw else
  (List.range 8).foldl (fun acc j =>
    acc ||| ((TopicFind.name q)[(i-1)*8+j]?.getD 0 |>.setWidth 64) <<< (8*j)) 0

def header {M : Type} (store : M → Word → Word → M) (p : Word) (m : M) :=
  store (store m p 1) (p+8) 0

def fill {M : Type} (q : Request) (store : M → Word → Word → M)
    (p : Word) (i : Nat) (m : M) : Nat → M
  | 0 => m
  | n+1 => fill q store p (i+1) (store m (p + displacement i) (keyWord q i)) n

def install {M : Type} (store : M → Word → Word → M) (p : Word)
    (q : Request) (m : M) (choice : Option Nat) : M :=
  match choice with
  | none => m
  | some i =>
    let row := record p q i
    fill q store (row+16) 0 (header store row m) 55

def reference {M : Type} (store : M → Word → Word → M) (p out : Word)
    (q : Request) (m : M) : M :=
  store (install store p q m (slot q)) out (index q (slot q))

def status (_q : Request) : Word := 0

end Libp2p.TopicGet
