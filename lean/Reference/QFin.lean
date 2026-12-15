import Reference.QStreamOf
import Reference.StreamRemoteFin
import Reference.Slot

namespace Libp2p.QFin

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
structure Request where
  id : Word
  extent : Nat
  geom : QStreamBind.Geometry
  map : Nat
  layout : QStreamBind.Layout extent geom map
  index : BitVec 32
  header : Word
  bound : Word
  flags : Word
  kind : Word
  size : Nat
  offset : Nat
  count : Nat

def query (q : Request) : QStreamOf.Lookup :=
  ⟨q.extent,q.geom,q.map,q.id,q.index,(Slot.high32 q.header).truncate 32,q.bound,q.layout⟩

def key (q : Request) := Slot.low32 q.id
def idx (q : Request) := q.index.zeroExtend 64
def hasKey (q : Request) := key q < word q.geom.count
def mapped (q : Request) := idx q < word q.geom.count
def live (q : Request) := Slot.high32 q.header ≠ 0
def same (q : Request) := q.bound = q.id
def hit (q : Request) := hasKey q ∧ mapped q ∧ live q ∧ same q
instance (q : Request) : Decidable (hasKey q) := by unfold hasKey; infer_instance
instance (q : Request) : Decidable (mapped q) := by unfold mapped; infer_instance
instance (q : Request) : Decidable (live q) := by unfold live; infer_instance
instance (q : Request) : Decidable (same q) := by unfold same; infer_instance
instance (q : Request) : Decidable (hit q) := by unfold hit; infer_instance

def entry (p : Word) (q : Request) := p + word q.map + (key q <<< 2)
def record (p : Word) (q : Request) := p + (idx q * 368 + word q.geom.start)
def token (q : Request) := (q.header <<< 32) ||| idx q
def fin (q : Request) : StreamRemoteFin.Request :=
  ⟨q.flags,q.kind,q.size,q.offset,q.count,token q⟩

def status (q : Request) : Word :=
  if (query q).result = 0 then 0 else StreamRemoteFin.status (fin q)
def reference {M : Type} (store : M → Word → Word → M)
    (state actions : Word) (q : Request) (m : M) :=
  if (query q).result = 0 then m else
    StreamRemoteFin.reference store (state + word (query q).result) actions (fin q) m

def route {α : Type} (q : Request) (start checkMap checkLive matchID skip selected : List α) :=
  start ++ (if hasKey q then checkMap ++
    (if mapped q then checkLive ++
      (if live q then matchID ++ (if same q then selected else skip) else skip)
     else skip)
   else skip)

end Libp2p.QFin
