import Reference.Stream

namespace Libp2p.ConnPending

abbrev Word := BitVec 64

structure Entry where
  index : Nat
  flags : Word
  recv : Word
  queue : Word
  window : Word
  deriving DecidableEq

structure Request where
  extent : Nat
  table : Nat
  slots : Nat
  flags : Word
  pings : Word
  resets : Word
  chain : List Entry

def sentinel : Word := -1#64
def headIndex : List Entry → Word
  | [] => sentinel
  | e :: _ => BitVec.ofNat 64 e.index

def offset (q : Request) (e : Entry) : Nat := q.table + e.index * Stream.stride
def location (q : Request) (e : Entry) : Word := BitVec.ofNat 64 (offset q e)
def record (state : Word) (q : Request) (e : Entry) : Word := state + location q e

def Entry.control (e : Entry) := e.flags &&& 294#64
def Entry.fin (e : Entry) := e.flags &&& 24#64
def Entry.credit (e : Entry) := e.recv &&& 0xffffffffffff0000#64
def Request.yamux (q : Request) := q.flags &&& 2#64

/-- A dead stream needs drain work even if the queue is empty. -/
def active (q : Request) (e : Entry) : Bool :=
  e.control != 0 || e.fin == 8 || e.credit != 0 ||
    (e.queue != sentinel && (q.yamux == 0 || e.window != 0))

def lookup (q : Request) (rows : List Entry) : Word := if rows.any (active q) then 1 else 0

def reference (q : Request) : Word :=
  if q.pings != 0 || q.resets != 0 then 1 else lookup q q.chain

structure Valid (q : Request) : Prop where
  geometry : Stream.Valid q.extent ⟨q.table,q.slots⟩
  bounded : ∀ e ∈ q.chain, e.index < q.slots
  unique : (q.chain.map Entry.index).Nodup

def ChainAt (read : Word → Word) (state : Word) (q : Request) : List Entry → Prop
  | [] => True
  | e :: tail =>
    let slot := record state q e
    read (slot + 24#64) = e.flags ∧ read (slot + 64#64) = e.window ∧
    read (slot + 80#64) = e.recv ∧ read (slot + 88#64) = e.queue ∧
    read (slot + 112#64) = headIndex tail ∧ ChainAt read state q tail

def DataAt (read : Word → Word) (state conn : Word) (q : Request) : Prop :=
  read (state + 1312#64) = BitVec.ofNat 64 q.table ∧
  read (state + 1320#64) = BitVec.ofNat 64 q.slots ∧
  read (conn + 1520#64) = headIndex q.chain ∧ read (conn + 1496#64) = q.pings ∧
  read (conn + 1632#64) = q.resets ∧ read (conn + 8#64) = q.flags ∧ ChainAt read state q q.chain

inductive PublicRows : List Entry → List Entry → Prop
  | nil : PublicRows [] []
  | cons {e f : Entry} {es fs : List Entry}
      (pair : e.index = f.index ∧ e.control = f.control ∧ e.fin = f.fin ∧
        e.credit = f.credit ∧ e.queue = f.queue ∧ e.window = f.window)
      (rest : PublicRows es fs) : PublicRows (e :: es) (f :: fs)

def SameLayout (q r : Request) : Prop :=
  q.table = r.table ∧ q.pings = r.pings ∧ q.resets = r.resets ∧
    q.yamux = r.yamux ∧ PublicRows q.chain r.chain

structure Parts (α : Type) where
  empty : List α
  flags : Word → List α
  fin : List α
  credit : Word → List α
  queue : Word → List α
  mux : List α
  window : Word → List α
  advance : Word → List α

def visit {α : Type} (p : Parts α) (addr : Word) (q : Request) (e : Entry) : List α :=
  p.flags addr ++ if e.control ≠ 0 then [] else
  p.fin ++ if e.fin = 8 then [] else
  p.credit addr ++ if e.credit ≠ 0 then [] else
  p.queue addr ++ if e.queue = sentinel then [] else
  p.mux ++ if q.yamux = 0 then [] else p.window addr

def scan {α : Type} (state : Word) (q : Request) (p : Parts α) : List Entry → List α
  | [] => p.empty
  | e :: tail =>
    let addr := record state q e
    visit p addr q e ++ (if active q e then [] else p.advance addr ++ scan state q p tail)

def Outcome (q : Request) : Prop :=
  (reference q = 0#64 ∨ reference q = 1#64) ∧
    (reference q = 1#64 ↔ q.pings ≠ 0 ∨ q.resets ≠ 0 ∨ ∃ e ∈ q.chain, active q e = true)

end Libp2p.ConnPending
