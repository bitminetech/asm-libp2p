import Reference.AppStream

namespace Libp2p.OnStreamClose

abbrev Word := BitVec 64

structure Request where
  extent : Nat
  streams : Stream.Geometry
  handle : Word
  read : Nat → Word

abbrev Valid (q : Request) := Stream.Valid q.extent q.streams
def index (q : Request) := Slot.Handle.index q.handle
def slot (q : Request) := q.streams.start + index q * Stream.stride
def header (q : Request) := q.read (slot q)
def kind (q : Request) := q.read (slot q + 32)
def flags (q : Request) := q.read (slot q + 24)
def pending (q : Request) := flags q ||| 8#64

def selected (q : Request) := AppStream.lookup q.streams q.read q.handle

/-- Close changes only the FIN bit of a visible application stream. -/
def reference (q : Request) (off : Nat) : Word :=
  if selected q ≠ 0 ∧ off = selected q + 24 then q.read off ||| 8#64 else q.read off

def inTable (q : Request) := Slot.low32 q.handle < BitVec.ofNat 64 q.streams.count
def matchesGeneration (q : Request) := Slot.low32 (header q) = Slot.high32 q.handle
def live (q : Request) := Slot.high32 (header q) ≠ 0#64
def app (q : Request) := kind q = 3#64
def visible (q : Request) := AppStream.reported (flags q) = true
def hit (q : Request) := inTable q ∧ matchesGeneration q ∧ live q ∧ app q ∧ visible q

instance (q : Request) : Decidable (inTable q) := by unfold inTable; infer_instance
instance (q : Request) : Decidable (matchesGeneration q) := by unfold matchesGeneration; infer_instance
instance (q : Request) : Decidable (live q) := by unfold live; infer_instance
instance (q : Request) : Decidable (app q) := by unfold app; infer_instance
instance (q : Request) : Decidable (visible q) := by unfold visible; infer_instance
instance (q : Request) : Decidable (hit q) := by unfold hit; infer_instance

def record (state : Word) (q : Request) := state + BitVec.ofNat 64 (slot q)
def DataAt (read : Word → Word) (state event : Word) (q : Request) : Prop :=
  read (event + 16#64) = q.handle ∧
  read (state + 1320#64) = BitVec.ofNat 64 q.streams.count ∧
  read (state + 1312#64) = BitVec.ofNat 64 q.streams.start ∧
  (inTable q →
    read (record state q) = header q ∧
    read (record state q + 32#64) = kind q ∧
    read (record state q + 24#64) = flags q)

def SameLayout (q r : Request) : Prop :=
  q.streams.start = r.streams.start ∧ q.streams.count = r.streams.count ∧
  q.handle = r.handle ∧ header q = header r ∧ kind q = kind r ∧
    AppStream.reported (flags q) = AppStream.reported (flags r)

def Outcome (q : Request) : Prop :=
  selected q = (if hit q then slot q else 0) ∧
    ∀ off, reference q off = if hit q ∧ off = slot q + 24 then pending q else q.read off

def route {α : Type} (q : Request) (start probe used checkKind checkFlags mark finish : List α) :=
  start ++ (if inTable q then
    probe ++ (if matchesGeneration q then
      used ++ (if live q then
        checkKind ++ (if app q then
          checkFlags ++ (if visible q then mark else [])
          else [])
        else [])
      else [])
    else []) ++ finish

end Libp2p.OnStreamClose
