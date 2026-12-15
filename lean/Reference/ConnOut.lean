import Reference.MsPut
import Requirements.NoiseOut

namespace Libp2p.ConnOut

abbrev Word := BitVec 64
abbrev Byte := BitVec 8

structure Request where
  message : MsPut.Request
  used : Nat
  raw : Nat
  transport : Bool

def Request.lengths (q : Request) : NoiseOut.Lengths := ⟨q.used,q.raw⟩
def Valid (q : Request) := MsPut.Valid q.message ∧ NoiseOut.Valid q.lengths

def wire (q : Request) := MsPut.reference q.message
def reservation (q : Request) := NoiseOut.reserve q.lengths q.transport (wire q).length
def fits (q : Request) : Prop := q.message.total ≤ NoiseOut.capacity - q.used
instance (q : Request) : Decidable (fits q) := inferInstanceAs (Decidable (_ ≤ _))

def status (q : Request) : Word :=
  match reservation q with
  | .full => 1
  | .reserved .. => 0

def payload (q : Request) (i : Nat) := (wire q)[i]?.getD 0
def address (p : Word) (i : Nat) := p + BitVec.ofNat 64 i
def dest (conn : Word) (q : Request) := conn + 160 + BitVec.ofNat 64 q.used

def emit {M : Type} (write : M → Word → Byte → M) (dst : Word) (q : Request)
    (i : Nat) (m : M) : Nat → M
  | 0 => m
  | n+1 => emit write dst q (i+1) (write m (address dst i) (payload q i)) n

def book {M : Type} (store : M → Word → Word → M) (conn : Word)
    (q : Request) (m : M) (offsetOut : Option Word) : M :=
  match reservation q with
  | .full => m
  | .reserved off next =>
    let u := store m (conn+152) (BitVec.ofNat 64 next.used)
    let r := if q.transport then u else store u (conn+1624) (BitVec.ofNat 64 next.raw)
    match offsetOut with
    | some p => store r p (BitVec.ofNat 64 off)
    | none => r

/-- Commit the complete EthLib-framed message, or leave the connection unchanged.
The optional private word records the reservation offset in the caller's frame. -/
def reference {M : Type} (store : M → Word → Word → M) (write : M → Word → Byte → M)
    (conn : Word) (q : Request) (m : M) (offsetOut : Option Word := none) :=
  match reservation q with
  | .full => m
  | .reserved off _ =>
    emit write (conn+160+BitVec.ofNat 64 off) q 0 (book store conn q m offsetOut) (wire q).length

def Inputs (load : Word → Word) (get : Word → Byte) (conn src slice : Word) (q : Request) : Prop :=
  load slice = BitVec.ofNat 64 q.message.count ∧
  load (slice+8) = BitVec.ofNat 64 q.message.offset ∧
  (∀ i < q.message.count, get (address (MsPut.source src q.message) i) = q.message.payload i) ∧
  load (conn+152) = BitVec.ofNat 64 q.used ∧ load (conn+1624) = BitVec.ofNat 64 q.raw ∧
  ((load (conn+8) &&& 64) != 0) = q.transport

def SamePublic (q r : Request) : Prop :=
  MsPut.SameLayout q.message r.message ∧ q.used = r.used ∧ q.transport = r.transport

end Libp2p.ConnOut
