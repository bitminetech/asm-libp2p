import Requirements.KeepOutboundARM64

namespace Libp2p.KeepOutbound.ARM64
open Arm64
open Reference.KeepOutbound
open ListOutbound.ARM64 (Span)
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

def CodeByte (base address : Address) : Prop :=
  Span base (4 * words.length) address ∨ Span (outboundBase base) (4 * ListOutbound.ARM64.words.length) address

def stackBase (s : State) : Address := s.sp - 112#64

structure Context where
  base : Address
  array : Address
  limits : Address
  node : Address
  stack : Address
  extent : Nat
  start : Address
  count : Nat
  input : Input

def Context.cell (c : Context) (i : Nat) := c.array + BitVec.ofNat 64 (4*i)
def Context.stackAt (c : Context) (i : Nat) := c.stack + BitVec.ofNat 64 (8*i)
def Context.flags (c : Context) (peer : Peer) :=
  c.node + c.start + peer.setWidth 64 * 184 + 72

def ListByte (c : Context) (a : Address) : Prop := Span c.array (4*c.input.peers.length) a
def StackByte (c : Context) (a : Address) : Prop := Span c.stack 112 a
def NodeByte (c : Context) (a : Address) : Prop := Span c.node c.extent a

def Contents (c : Context) (m : Memory) (ps : List Peer) : Prop :=
  ∀ i v, ps[i]? = some v → m.read32 (c.cell i) = v

def Outside (c : Context) (m m' : Memory) : Prop :=
  ∀ a, ¬ StackByte c a → ¬ ListByte c a → m'.cells a = m.cells a

def Permissions (m n : Memory) : Prop := ∀ a, n.perm a = m.perm a

structure Entry (c : Context) (s : State) : Prop where
  running : s.status = .Running
  pc : s.pc = atSite c.base 0
  image : HasImage c.base s.mem
  array : s.readReg64 .x0 = c.array
  limits : s.readReg64 .x1 = c.limits
  node : s.readReg64 (.gpr 2) = c.node
  stack : stackBase s = c.stack
  stackFit : 112 ≤ s.sp.toNat
  stackAligned : s.spAligned = true
  frameAligned : c.stack.toNat % 16 = 0
  arrayAligned : c.array.toNat % 8 = 0
  limitsAligned : c.limits.toNat % 8 = 0
  nodeAligned : c.node.toNat % 8 = 0
  arraySpan : c.array.toNat + 262144 ≤ 2^64
  limitsSpan : c.limits.toNat + 24 ≤ 2^64
  nodeSpan : c.node.toNat + c.extent ≤ 2^64
  stackSpan : c.stack.toNat + 112 ≤ 2^64
  returnOutside : ¬ CodeByte c.base (s.readReg64 .lr)
  codeSpan : 1232 ≤ c.base.toNat ∧ c.base.toNat + 264 ≤ 2^64
  listSize : c.input.peers.length ≤ c.count
  peers : ∀ v ∈ c.input.peers, v.toNat < c.count
  layout : PeerAt.Layout c.extent c.start.toNat c.count
  held : (s.mem.read64 c.limits).toNat = c.input.kept
  size : (s.mem.read64 (c.limits+8)).toNat = c.input.peers.length
  quota : (s.mem.read64 (c.limits+16)).toNat = c.input.quota
  total : (s.mem.read64 c.node).toNat = c.extent
  table : s.mem.read64 (c.node+1328) = c.start
  peerCount : (s.mem.read64 (c.node+1328+8)).toNat = c.count
  directions : ∀ v ∈ c.input.peers, ListOutbound.outbound (s.mem.read64 (c.flags v)) = c.input.outbound v
  list : Contents c s.mem c.input.peers
  listRead : ∀ i < c.input.peers.length, s.mem.canRead (c.cell i) 4 = true
  listWrite : ∀ i < c.input.peers.length, s.mem.canWrite (c.cell i) 4 = true
  limitsRead : ∀ i < 3, s.mem.canRead (c.limits + BitVec.ofNat 64 (8*i)) 8 = true
  nodeRead : ∀ a, (∀ i : Fin 8, NodeByte c (a + BitVec.ofNat 64 i.val)) → s.mem.canRead a 8 = true
  stackRead : ∀ i < 14, s.mem.canRead (c.stackAt i) 8 = true
  stackWrite : ∀ i < 14, s.mem.canWrite (c.stackAt i) 8 = true
  nodeApart : ∀ a, NodeByte c a → ¬StackByte c a ∧ ¬Span c.array 262144 a
  limitsApart : ∀ a, Span c.limits 24 a → ¬StackByte c a ∧ ¬Span c.array 262144 a
  arrayApart : ∀ a, Span c.array 262144 a → ¬StackByte c a ∧ ¬CodeByte c.base a
  stackApart : ∀ a, StackByte c a → ¬CodeByte c.base a

end Libp2p.KeepOutbound.ARM64
