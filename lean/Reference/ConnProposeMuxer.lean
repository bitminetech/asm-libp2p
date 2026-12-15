import Reference.MsPut
import Requirements.NoiseOut

namespace Libp2p.ConnProposeMuxer

abbrev Word := BitVec 64
abbrev Byte := BitVec 8
abbrev word := BitVec.ofNat 64

structure Request where
  flags : Word
  used : Nat
  muxers : Word

def fits (q : Request) := q.used ≤ 734
def yamux (q : Request) := q.muxers &&& 1 ≠ 0
instance (q : Request) : Decidable (fits q) := by unfold fits; infer_instance
instance (q : Request) : Decidable (yamux q) := by unfold yamux; infer_instance
def sent (q : Request) := q.flags ||| 16
def updated (q : Request) := if yamux q then sent q else sent q ||| 128
def mplex (q : Request) := updated q &&& 128 ≠ 0
instance (q : Request) : Decidable (mplex q) := by unfold mplex; infer_instance

def header : List Byte := [47,109,117,108,116,105,115,116,114,101,97,109,47,49,46,48,46,48,10]
def yamuxName : List Byte := [47,121,97,109,117,120,47,49,46,48,46,48,10]
def mplexName : List Byte := [47,109,112,108,101,120,47,54,46,55,46,48,10]
def proposal (useMplex : Bool) : List Byte :=
  MsPut.reference ⟨0,header⟩ ++ MsPut.reference ⟨0,if useMplex then mplexName else yamuxName⟩

def wire (q : Request) := proposal (decide (mplex q))
def payload (q : Request) (i : Nat) := (wire q)[i]?.getD 0
def address (p : Word) (i : Nat) := p + word i
def source (p : Word) (q : Request) := if mplex q then p+40 else p
def dest (p : Word) (q : Request) := p + 160 + word q.used

def Table (get : Word → Byte) (p : Word) :=
  ∀ (which : Bool) (i : Nat), i < 34 →
    get (address (if which then p+40 else p) i) = (proposal which)[i]?.getD 0

def Inputs (load : Word → Word) (get : Word → Byte) (c table mux : Word) (q : Request) :=
  load (c+152) = word q.used ∧ load (c+8) = q.flags ∧ load mux = q.muxers ∧ Table get table

def status (q : Request) : Word := if fits q then 0 else 1

def emit {M : Type} (write : M → Word → Byte → M) (dst : Word) (q : Request)
    (i : Nat) (m : M) : Nat → M
  | 0 => m
  | n+1 => emit write dst q (i+1) (write m (address dst i) (payload q i)) n

def book {M : Type} (store : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  store (store m (p+8) (updated q)) (p+152) (word (q.used+34))

/-- Reserve the complete framed pair before changing any connection bytes. -/
def reference {M : Type} (store : M → Word → Word → M) (write : M → Word → Byte → M)
    (p : Word) (q : Request) (m : M) :=
  if fits q then emit write (dest p q) q 0 (book store p q m) (wire q).length else m

end Libp2p.ConnProposeMuxer
