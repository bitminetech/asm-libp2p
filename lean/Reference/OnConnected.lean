import Reference.Conn
import Reference.MsPut
import Requirements.NoiseOut

namespace Libp2p.OnConnected

abbrev Word := BitVec 64
abbrev Byte := BitVec 8
abbrev word := BitVec.ofNat 64

structure Request where
  handle : Word
  geom : Conn.Geometry
  header : Word
  flags : Word
  used : Nat

def index (q : Request) := Slot.low32 q.handle
def offset (q : Request) := index q * 1680 + word q.geom.start
def record (state : Word) (q : Request) := state + offset q
def inTable (q : Request) := index q < word q.geom.count
def dialing (q : Request) := q.header = Slot.high32 q.handle ||| 4294967296
def tcp (q : Request) := q.flags &&& 1024 = 0
def hit (q : Request) := inTable q ∧ dialing q ∧ tcp q
def fits (q : Request) := q.used ≤ 740
def commit (q : Request) := hit q ∧ fits q
instance (q : Request) : Decidable (inTable q) := by unfold inTable; infer_instance
instance (q : Request) : Decidable (dialing q) := by unfold dialing; infer_instance
instance (q : Request) : Decidable (tcp q) := by unfold tcp; infer_instance
instance (q : Request) : Decidable (hit q) := by unfold hit; infer_instance
instance (q : Request) : Decidable (fits q) := by unfold fits; infer_instance
instance (q : Request) : Decidable (commit q) := by unfold commit; infer_instance
def updated (q : Request) := q.flags ||| 16
def security (q : Request) := q.header ||| 8589934592
def header : List Byte := [47,109,117,108,116,105,115,116,114,101,97,109,47,49,46,48,46,48,10]
def noise : List Byte := [47,110,111,105,115,101,10]
def wire (_ : Request) : List Byte :=
  MsPut.reference ⟨0,header⟩ ++ MsPut.reference ⟨0,noise⟩

def payload (q : Request) (i : Nat) := (wire q)[i]?.getD 0
def address (p : Word) (i : Nat) := p + word i
def dest (p : Word) (q : Request) := p + 160 + word q.used

def Inputs (load : Word → Word) (get : Word → Byte) (state table event : Word) (q : Request) :=
  load (event+16) = q.handle ∧ load (state+1304) = word q.geom.count ∧
  load (state+1296) = word q.geom.start ∧
  (inTable q → load (record state q) = q.header ∧ load (record state q+8) = q.flags ∧
    load (record state q+152) = word q.used) ∧
  ∀ i, i < 28 → get (address table i) = payload q i

def status (q : Request) : Word := if hit q ∧ ¬ fits q then 1 else 0

def emit {M : Type} (write : M → Word → Byte → M) (dst : Word) (q : Request)
    (i : Nat) (m : M) : Nat → M
  | 0 => m
  | n+1 => emit write dst q (i+1) (write m (address dst i) (payload q i)) n

def book {M : Type} (store : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  let a := store (store m p (security q)) (p+8) (updated q)
  store (store a (p+152) (word (q.used+28))) (p+1624) (word (q.used+28))

/-- Reserve the complete framed pair before changing any connection bytes. -/
def reference {M : Type} (store : M → Word → Word → M) (write : M → Word → Byte → M)
    (state : Word) (q : Request) (m : M) :=
  let p := record state q
  if commit q then emit write (dest p q) q 0 (book store p q m) (wire q).length else m

end Libp2p.OnConnected
