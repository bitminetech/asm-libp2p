import Requirements.KeepOutboundX86_64

namespace Libp2p.KeepOutbound.X86_64
open X86
open Reference.KeepOutbound
open ListOutbound.X86_64 (Span)
open VarintLength.X86_64 (ambient)
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

structure Context where
  base : Val
  array : Val
  limits : Val
  node : Val
  stack : Val
  extent : Nat
  start : Val
  count : Nat
  stop : Val
  input : Input

def Context.cell (c : Context) (i : Nat) := c.array + BitVec.ofNat 64 (4*i)
def Context.slot (c : Context) (i : Nat) := c.stack + BitVec.ofNat 64 (8*i)
def Context.flags (c : Context) (peer : Peer) :=
  c.node + c.start + peer.setWidth 64 * 184 + 72

def ListByte (c : Context) (a : Val) : Prop := Span c.array (4*c.input.peers.length) a
def StackByte (c : Context) (a : Val) : Prop := Span c.stack 120 a
def NodeByte (c : Context) (a : Val) : Prop := Span c.node c.extent a
def CodeByte (c : Context) (a : Val) : Prop :=
  Span c.base image.length a ∨ Span (outboundBase c.base) ListOutbound.X86_64.image.length a

def Contents (c : Context) (m : Mem) (ps : List Peer) : Prop :=
  ∀ i v, ps[i]? = some v → m.readSize .d (c.cell i) = v.setWidth 64

def Outside (c : Context) (m n : Mem) : Prop :=
  ∀ a, ¬ Span c.stack 112 a → ¬ ListByte c a → n.read a = m.read a

structure Entry (c : Context) (s : Cpu) : Prop where
  running : s.ms = none
  pc : s.rip = c.base
  code : ImageLoaded c.base s.mem
  lookup : ListOutbound.X86_64.ImageLoaded (outboundBase c.base) s.mem
  array : s.regs.rdi = c.array
  limits : s.regs.rsi = c.limits
  node : s.regs.rdx = c.node
  stack : s.regs.rsp = c.slot 14
  returnWord : s.mem.readSize .q (c.slot 14) = c.stop
  frameAligned : c.stack.toNat % 16 = 8
  arrayAligned : c.array.toNat % 8 = 0
  limitsAligned : c.limits.toNat % 8 = 0
  nodeAligned : c.node.toNat % 8 = 0
  arraySpan : c.array.toNat + 262144 ≤ 2^64
  limitsSpan : c.limits.toNat + 24 ≤ 2^64
  nodeSpan : c.node.toNat + c.extent ≤ 2^64
  stackSpan : c.stack.toNat + 120 ≤ 2^64
  codeSpan : 1312 ≤ c.base.toNat ∧ c.base.toNat + 280 ≤ 2^64
  returnOutside : ¬ CodeByte c c.stop
  returnCanonical : canonical c.stop = true
  canonicalCode : ∀ a, CodeByte c a → canonical a = true
  canonicalStack : ∀ a, StackByte c a → canonical a = true
  canonicalArray : ∀ a, Span c.array 262144 a → canonical a = true
  canonicalLimits : ∀ a, Span c.limits 24 a → canonical a = true
  canonicalNode : ∀ a, NodeByte c a → canonical a = true
  listSize : c.input.peers.length ≤ c.count
  peers : ∀ v ∈ c.input.peers, v.toNat < c.count
  layout : PeerAt.Layout c.extent c.start.toNat c.count
  held : (s.mem.readSize .q c.limits).toNat = c.input.kept
  size : (s.mem.readSize .q (c.limits+8)).toNat = c.input.peers.length
  quota : (s.mem.readSize .q (c.limits+16)).toNat = c.input.quota
  total : (s.mem.readSize .q c.node).toNat = c.extent
  table : s.mem.readSize .q (c.node+1328) = c.start
  peerCount : (s.mem.readSize .q (c.node+1328+8)).toNat = c.count
  directions : ∀ v ∈ c.input.peers,
    ListOutbound.outbound (s.mem.readSize .q (c.flags v)) = c.input.outbound v
  list : Contents c s.mem c.input.peers
  nodeApart : ∀ a, NodeByte c a → ¬StackByte c a ∧ ¬Span c.array 262144 a
  limitsApart : ∀ a, Span c.limits 24 a → ¬StackByte c a ∧ ¬Span c.array 262144 a
  arrayApart : ∀ a, Span c.array 262144 a → ¬StackByte c a ∧ ¬CodeByte c a
  stackApart : ∀ a, StackByte c a → ¬CodeByte c a

end Libp2p.KeepOutbound.X86_64
