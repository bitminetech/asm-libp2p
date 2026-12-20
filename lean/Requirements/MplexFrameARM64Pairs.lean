import Requirements.MplexFrameARM64Execution

namespace Libp2p.MplexFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



def Pair (c : Call) (x y : Record) : Stage → Prop
  | .code ev => Segment c.base x.1 ev x.2.1 ∧ Segment c.base y.1 ev y.2.1
  | .fail => ∃ a b, x.2.2 = some a ∧ y.2.2 = some b ∧
      MuxError.ARM64.SameTrace (c.inner c.a.q.error) a b
  | .find => MuxFind.ARM64.events c.find x.1 (query c.a.q) =
      MuxFind.ARM64.events c.find y.1 (query c.a.q)
  | .resolve => StreamIndex.ARM64.callTrace c.slotIndex x.1 = StreamIndex.ARM64.callTrace c.slotIndex y.1
  | .reset => MuxRst.ARM64.callTrace c.reset x.1 c.a.q.resets = MuxRst.ARM64.callTrace c.reset y.1 c.a.q.resets
  | .create =>
      (StreamNew.ARM64.stages c.a.q.stream).map (StreamNew.ARM64.event c.create x.1 c.a.q.stream) =
        (StreamNew.ARM64.stages c.a.q.stream).map (StreamNew.ARM64.event c.create y.1 c.a.q.stream) ∧
      StreamNew.ARM64.lookupTrace c.create x.1 c.a.q.stream =
        StreamNew.ARM64.lookupTrace c.create y.1 c.a.q.stream
  | .closeFrame =>
      MuxEndFrame.ARM64.entry c.finishFrame x.1 c.a.q.finish =
        MuxEndFrame.ARM64.entry c.finishFrame y.1 c.a.q.finish ∧
      MuxEndFrame.ARM64.exitPath c.finishFrame x.1 = MuxEndFrame.ARM64.exitPath c.finishFrame y.1 ∧
      ∃ records, MuxEndFrame.ARM64.Traced c.finishFrame x.1 x.2.1 c.a.q.finish records ∧
        MuxEndFrame.ARM64.Traced c.finishFrame y.1 y.2.1 c.a.q.finish records

def Pairs (c : Call) : List Stage → Report → Report → Prop
  | [], [], [] => True
  | k::ks, x::xs, y::ys => Pair c x y k ∧ Pairs c ks xs ys
  | _, _, _ => False

def SameTrace (c : Call) (xs ys : Report) := Pairs c (route c) xs ys

def PublicTraceClaim : Prop := ∀ c s t, Entry c s → Entry c t →
  ∃ xs ys u v, Execution c s xs u ∧ Execution c t ys v ∧ SameTrace c xs ys

end Libp2p.MplexFrame.ARM64
