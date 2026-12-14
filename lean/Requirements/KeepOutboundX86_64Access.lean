import Requirements.KeepOutboundX86_64Entry

namespace Libp2p.KeepOutbound.X86_64
open X86
open Reference.KeepOutbound
open ListOutbound.X86_64 (Span)
open VarintLength.X86_64 (ambient)
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

abbrev Access := ListOutbound.X86_64.Access

inductive Permitted (c : Context) : Access → Prop where
  | stack {i : Nat} {w : Bool} (fit : i < 14) : Permitted c (w,c.slot i,8)
  | ret : Permitted c (false,c.slot 14,8)
  | limit {i : Nat} (fit : i < 3) :
      Permitted c (false,c.limits + BitVec.ofNat 64 (8*i),8)
  | list {i : Nat} {w : Bool} (fit : i < c.input.peers.length) : Permitted c (w,c.cell i,4)
  | node {p : Val} (fit : ∀ a, Span p 8 a → NodeByte c a) : Permitted c (false,p,8)

def Safe (c : Context) (tr : List Event) := ∀ ev ∈ tr, ∀ a ∈ ev.2, Permitted c a

end Libp2p.KeepOutbound.X86_64
