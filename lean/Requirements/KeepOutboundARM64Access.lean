import Requirements.KeepOutboundARM64
import Requirements.KeepOutboundARM64Entry

namespace Libp2p.KeepOutbound.ARM64
open Arm64
open Reference.KeepOutbound
open ListOutbound.ARM64 (Span)
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

/-- Data accesses are confined to the initialized list, bounded node, limits and private frame. -/
inductive Permitted (c : Context) : Option ListOutbound.ARM64.DataAccess → Prop where
  | none : Permitted c none
  | stack {off n : Nat} {w : Bool} (fits : off+n ≤ 112) :
      Permitted c (some ⟨c.stack + BitVec.ofNat 64 off,n,w⟩)
  | limits {off n : Nat} (fits : off+n ≤ 24) :
      Permitted c (some ⟨c.limits + BitVec.ofNat 64 off,n,false⟩)
  | list {i : Nat} {w : Bool} (fits : i < c.input.peers.length) :
      Permitted c (some ⟨c.cell i,4,w⟩)
  | node {p : Address} (fits : ∀ a, Span p 8 a → NodeByte c a) :
      Permitted c (some ⟨p,8,false⟩)

def Safe (c : Context) (tr : List Access) : Prop := ∀ event ∈ tr, Permitted c event.2

end Libp2p.KeepOutbound.ARM64
