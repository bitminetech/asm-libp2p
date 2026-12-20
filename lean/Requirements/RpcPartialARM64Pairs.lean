import Requirements.RpcPartialARM64Execution
import Models.RpcPartialARM64Events
import Models.RpcPartialARM64Decoder

namespace Libp2p.RpcPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



def Pair (c : Call) (es : List Observation) (x y : Record) : Stage → Prop
  | .code ev => Segment c.base x.1 ev x.2 ∧ Segment c.base y.1 ev y.2
  | .parsePacket => Decoding c (c.a.q.bytes.length+1) 0 x.1 x.2 es ∧
      Decoding c (c.a.q.bytes.length+1) 0 y.1 y.2 es
  | .digest f => Hash.ARM64.callTrace c.digest x.1 (topic c.a.q f) = Hash.ARM64.callTrace c.digest y.1 (topic c.a.q f)
  | .find f => TopicFind.ARM64.events c.find x.1 (query c.a.q f) = TopicFind.ARM64.events c.find y.1 (query c.a.q f)
  | .reserve f => ShellEvent.ARM64.events c.reserve x.1 (action c.a.q f) = ShellEvent.ARM64.events c.reserve y.1 (action c.a.q f)

def Pairs (c : Call) (es : List Observation) : List Stage → Report → Report → Prop
  | [], [], [] => True
  | k::ks, x::xs, y::ys => Pair c es x y k ∧ Pairs c es ks xs ys
  | _, _, _ => False

def PublicTraceClaim : Prop := ∀ c s t, Entry c s → Entry c t →
  ∃ es xs ys u v, Execution c s es xs u ∧ Execution c t es ys v ∧ Pairs c es (route c) xs ys

end Libp2p.RpcPartial.ARM64
