import Reference.PbNext
import Reference.MeshRemove

namespace Libp2p.CtlPrune

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Profile := MeshRemove.Profile

structure Row where
  name : List UInt8
  mesh : MeshRemove.Request
  backoff : Word

structure Request extends PbNext.Request where
  count : Nat
  defaultMs : Word
  now : Word
  scoring : Word
  row : Nat → Row

structure Fields where
  start : Nat
  size : Word
  delay : Word

def initial (q : Request) : Fields := ⟨0, -1, q.defaultMs⟩

def next (q : Request) (n : Nat) : PbNext.Request :=
  ⟨(q.offset+n)%8, q.input.drop n⟩

def duration (seconds : Word) : Word :=
  (if seconds < 86400 then seconds else 86400) * 1000

def accept (f : Fields) (n : Nat) (r : PbNext.Response) : Fields :=
  if r.key >>> 3 = 1 then
    if r.key &&& 7 = 2 then ⟨n+r.value.toNat, r.length, f.delay⟩ else f
  else if r.key >>> 3 = 3 then
    if r.key &&& 7 = 0 then {f with delay := duration r.value} else f
  else f

/-- Keep the last correctly typed topic and backoff. A malformed field
    stops decoding and preserves earlier values. -/
def parse (q : Request) : Nat → Nat → Fields → Fields
  | 0, _, f => f
  | fuel+1, n, f =>
    let r := PbNext.reference (next q n)
    if r.found = 1 then parse q fuel (n+r.next.toNat) (accept f n r) else f

def fields (q : Request) := parse q (q.input.length+1) 0 (initial q)
def name (q : Request) := (q.input.drop (fields q).start).take (fields q).size.toNat
def usable (q : Request) := (fields q).size.toNat ≤ 256
instance (q : Request) : Decidable (usable q) := by unfold usable; infer_instance

def hit (q : Request) (i : Nat) :=
  (q.row i).mesh.departure.used ≠ 0 ∧ (q.row i).name = name q

instance (q : Request) (i : Nat) : Decidable (hit q i) := by unfold hit; infer_instance

def lookup (q : Request) : Nat → Nat → Option Nat
  | 0, _ => none
  | left+1, i => if hit q i then some i else lookup q left (i+1)

def target (q : Request) := if usable q then lookup q q.count 0 else none
def joined (r : Row) := ScoreMeshLeave.joined r.mesh.departure
instance (r : Row) : Decidable (joined r) := by unfold joined; infer_instance
def deadline (q : Request) := q.now + (fields q).delay

structure Values where
  failure : Word
  member : Word
  mesh : Word
  backoff : Word

def original (r : Row) : Values :=
  ⟨r.mesh.departure.failure,r.mesh.departure.member,r.mesh.mesh,r.backoff⟩

def pruned (p : Profile) (q : Request) (r : Row) : Values :=
  let untilMs := if r.backoff < deadline q then deadline q else r.backoff
  if joined r then
    let (_,failure,member,count) := MeshRemove.reference p r.mesh
    ⟨failure,member,count,untilMs⟩
  else {original r with backoff := untilMs}

/-- ControlPrune discards peer exchange records, updates the selected
    membership and never shortens an existing backoff. -/
def reference (p : Profile) (q : Request) : Word × (Nat → Values) :=
  (0,fun i => if target q = some i then pruned p q (q.row i) else original (q.row i))

end Libp2p.CtlPrune
