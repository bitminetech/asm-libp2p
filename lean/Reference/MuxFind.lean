import Reference.Stream

namespace Libp2p.MuxFind

abbrev Word := BitVec 64

structure Entry where
  index : Nat
  id : Word
  flags : Word
  deriving DecidableEq

structure Request where
  extent : Nat
  table : Nat
  slots : Nat
  id : Word
  side : Word
  chain : List Entry

def sentinel : Word := -1#64
def headIndex : List Entry → Word
  | [] => sentinel
  | e :: _ => BitVec.ofNat 64 e.index

def offset (q : Request) (e : Entry) : Nat := q.table + e.index * Stream.stride
def location (q : Request) (e : Entry) : Word := BitVec.ofNat 64 (offset q e)
def record (state : Word) (q : Request) (e : Entry) : Word := state + location q e
def qualifies (q : Request) (e : Entry) := e.id == q.id && (e.flags &&& 1#64) == q.side

/-- The chain starts at C_STREAM_HEAD and follows S_NEXT until NONE.
    Only the local bit and ID participate in matching. -/
def lookup (q : Request) (rows : List Entry) : Word :=
  ((rows.find? (qualifies q)).map (location q)).getD 0

def reference (q : Request) := lookup q q.chain

structure Valid (q : Request) : Prop where
  geometry : Stream.Valid q.extent ⟨q.table,q.slots⟩
  side : q.side = 0 ∨ q.side = 1
  bounded : ∀ e ∈ q.chain, e.index < q.slots
  unique : (q.chain.map Entry.index).Nodup

/-- Logical fields in the initialized stream array. Bytes outside the chain are immaterial. -/
def ChainAt (read : Word → Word) (state : Word) (q : Request) : List Entry → Prop
  | [] => True
  | e :: tail =>
    let slot := record state q e
    read (slot + 16#64) = e.id ∧ read (slot + 24#64) = e.flags ∧
    read (slot + 112#64) = headIndex tail ∧ ChainAt read state q tail

def DataAt (read : Word → Word) (state query : Word) (q : Request) : Prop :=
  read (state + 1312#64) = BitVec.ofNat 64 q.table ∧
  read (state + 1320#64) = BitVec.ofNat 64 q.slots ∧
  read query = headIndex q.chain ∧ read (query + 8#64) = q.id ∧
  read (query + 16#64) = q.side ∧ ChainAt read state q q.chain

inductive PublicRows : List Entry → List Entry → Prop
  | nil : PublicRows [] []
  | cons {e f : Entry} {es fs : List Entry}
      (pair : e.index = f.index ∧ e.id = f.id ∧ (e.flags &&& 1#64) = (f.flags &&& 1#64))
      (rest : PublicRows es fs) : PublicRows (e :: es) (f :: fs)

def SameLayout (q r : Request) : Prop :=
  q.table = r.table ∧ q.id = r.id ∧ q.side = r.side ∧ PublicRows q.chain r.chain

def scan {α : Type} (state : Word) (q : Request) (empty : List α)
    (test side advance : Word → List α) : List Entry → List α
  | [] => empty
  | e :: tail =>
    let p := record state q e
    test p ++ (if e.id = q.id then side p else []) ++
      (if qualifies q e then [] else advance p ++ scan state q empty test side advance tail)

def Outcome (q : Request) : Prop :=
  reference q = 0#64 ∨ ∃ e ∈ q.chain, qualifies q e = true ∧
      reference q = location q e ∧ 0 < offset q e ∧ offset q e + 368 ≤ q.extent

end Libp2p.MuxFind
