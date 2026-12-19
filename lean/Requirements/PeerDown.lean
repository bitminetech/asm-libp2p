import Models.Copy
import Reference.PeerDown
import Requirements.GossipPeerDownView

namespace Libp2p.PeerDown

export GossipPeerDown (covers disjoint View writeView)

structure Args where
  state : Word
  request : Word
  actions : Word
  q : Request

def Args.child (a : Args) : GossipPeerDown.Args := ⟨a.state,a.request,a.q.departure⟩
def Args.peer (a : Args) := a.state + word a.q.peerOffset
def Args.record (a : Args) := a.actions + word a.q.action.cursor
def Args.source (a : Args) := a.peer + 24
def Args.target (a : Args) := a.record + 32
def Args.input (a : Args) (x : Word) := a.child.input x ∨ x = a.request+40
def Args.peerWrite (a : Args) (x : Word) :=
  x = a.peer ∨ x = a.peer+8 ∨ x = a.peer+80 ∨ x = a.peer+88 ∨ x = a.peer+152
def Args.actionWrite (a : Args) (x : Word) :=
  ShellEvent.Fits a.q.action ∧ (x = a.record+16 ∨ x = a.record+24)
def Args.mutable (a : Args) (x : Word) := a.peerWrite x ∨ a.actionWrite x
def Args.actionHeader (a : Args) (x : Word) :=
  x = a.actions ∨ x = a.actions+8 ∨ x = a.actions+16
def Args.dataWord (a : Args) (x : Word) :=
  a.mutable x ∨ x = a.peer+16 ∨ x = a.child.scoring ∨ x = a.state+984 ∨
    a.actionHeader x ∨ a.child.dataWord x
def Args.actionBytes (a : Args) (x : Word) := covers a.actions a.q.extent x
def Args.stateBytes (a : Args) (x : Word) := covers a.state a.q.departure.extent x
def Args.changes (a : Args) (x : Word) :=
  a.child.changes x ∨ a.actionBytes x ∨ covers a.child.cell a.q.release.span x ∨
  ∃ y, a.peerWrite y ∧ covers y 8 x

structure Geometry (a : Args) : Prop where
  gossip : GossipPeerDown.Geometry a.child
  action : ShellEvent.Valid a.q.action
  release : PeerRelease.Valid a.q.release
  index : a.q.departure.peer.toNat < 2^32
  peerAligned : a.q.peerOffset % 8 = 0
  peerFits : a.q.peerOffset + 184 ≤ a.q.departure.extent
  idFits : a.q.id.length ≤ 48
  actionAligned : a.actions.toNat % 8 = 0
  actionFits : a.actions.toNat + a.q.extent ≤ 2^64
  requestFits : a.request.toNat + 48 ≤ 2^64
  separate : ∀ x, a.stateBytes x → ¬a.actionBytes x
  privateRequest : ∀ x, covers a.request 48 x → ¬a.stateBytes x ∧ ¬a.actionBytes x
  peerLayout : ∀ x, covers a.peer 184 x → a.stateBytes x ∧ ¬a.child.changes x ∧
    ¬covers a.child.cell a.q.release.span x
  rowLayout : ∀ x, covers a.child.cell a.q.release.span x → a.stateBytes x
  config : ∀ x, covers a.child.scoring 8 x ∨ covers (a.state+984) 8 x →
    a.stateBytes x ∧ ¬a.child.changes x ∧ ¬covers a.peer 184 x ∧ ¬covers a.child.cell a.q.release.span x
  actionFields : ∀ y, a.actionWrite y → ∀ x, covers y 8 x → a.actionBytes x
  header : ∀ y, a.actionHeader y → ∀ x, covers y 8 x → a.actionBytes x
  destination : ShellEvent.Fits a.q.action → ∀ x, covers a.target 48 x → a.actionBytes x

def ListHeader (a : Args) (m : View) :=
  m a.actions = word a.q.extent ∧ m (a.actions+8) = 24 ∧ m (a.actions+16) = word a.q.written

structure Inputs (a : Args) (m : View) : Prop where
  gossip : GossipPeerDown.Inputs a.child m
  offset : m (a.request+40) = word a.q.peerOffset
  retain : m (a.state+984) = a.q.retention
  slot : m a.peer = (1#32 ++ a.q.generation)
  length : m (a.peer+16) = word a.q.id.length
  header : ListHeader a m

def Identity (a : Args) (byteAt : Word → BitVec 8) :=
  ∀ i (hi : i < a.q.id.length), byteAt (a.source + word i) = a.q.id[i]

def Descriptor (a : Args) (m : View) (x : Word) :=
  m x = 0 ∧ m (x+8) = 48 ∧ m (x+16) = 48 ∧ m (x+24) = 0 ∧
  m (x+32) = 0 ∧ m (x+40) = word a.q.id.length

theorem Args.changing {a : Args} {x : Word} (g : Geometry a) (h : a.mutable x) :
    ∀ b, covers x 8 b → a.changes b := by
  intro b hb
  rcases h with h|h
  · exact .inr (.inr (.inr ⟨x,h,hb⟩))
  · exact .inr (.inl (g.actionFields x h b hb))

def jobWords (a : Args) : Copy.WordJob :=
  ⟨0,48,48,0,0,word a.q.id.length⟩

def Delivered (a : Args) (read : Word → BitVec 8) : Prop :=
  ∀ i (hi : i < a.q.id.length), read (a.target+word i) = a.q.id[i]

def CopyView (a : Args) (before after : Word → BitVec 8) :=
  ∀ x : Word, after x = if Copy.Within a.target.toNat a.q.id.length x.toNat then
    before (word (a.source.toNat + (x.toNat - a.target.toNat))) else before x

end Libp2p.PeerDown
