import Requirements.RpcSubX86_64Execution
import Models.RpcSubX86_64Events
import Models.RpcSubX86_64Decoder

namespace Libp2p.RpcSub.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)



def Pair (rights : Rights) (c : Call) (es : List Observation) (x y : Record) : Stage → Prop
  | .code ev => Segment rights c.base x.1 ev x.2 ∧ Segment rights c.base y.1 ev y.2
  | .parsePacket => Decoding rights c (c.a.q.bytes.length+1) 0 x.1 x.2 es ∧
      Decoding rights c (c.a.q.bytes.length+1) 0 y.1 y.2 es
  | .digest f => Hash.X86_64.callTrace c.digest x.1 (topic c.a.q f) = Hash.X86_64.callTrace c.digest y.1 (topic c.a.q f)
  | .find f => TopicFind.X86_64.events c.find x.1 (query c.a.q f) = TopicFind.X86_64.events c.find y.1 (query c.a.q f)
  | .notify f => PeerTopic.X86_64.events c.notify x.1 (notification c.a.q f) = PeerTopic.X86_64.events c.notify y.1 (notification c.a.q f)

  | .remove i => ∃ l, LeaveRun rights c i x.1 x.2 l ∧ LeaveRun rights c i y.1 y.2 l

def Pairs (rights : Rights) (c : Call) (es : List Observation) : List Stage → Report → Report → Prop
  | [], [], [] => True
  | k::ks, x::xs, y::ys => Pair rights c es x y k ∧ Pairs rights c es ks xs ys
  | _, _, _ => False

def PublicTraceClaim : Prop := ∀ rights c s t, Entry rights c s → Entry rights c t →
  ∃ es xs ys u v, Execution rights c s es xs u ∧ Execution rights c t es ys v ∧ Pairs rights c es (route c) xs ys

end Libp2p.RpcSub.X86_64
