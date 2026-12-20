import Requirements.YamuxFrameARM64Execution

namespace Libp2p.YamuxFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



def Pair (c : Call) (x y : Record) : Stage → Prop
  | .code ev => Segment c.base x.1 ev x.2.1 ∧ Segment c.base y.1 ev y.2.1
  | .fail => ∃ a b, x.2.2 = some a ∧ y.2.2 = some b ∧
      MuxError.ARM64.SameTrace (c.inner c.a.q.error) a b
  | .resolve => StreamIndex.ARM64.callTrace c.slotIndex x.1 = StreamIndex.ARM64.callTrace c.slotIndex y.1
  | .choose => ∃ records,
      YamuxStream.ARM64.Observed c.choose x.1 c.a.q.stream x.1 x.2.1 (YamuxStream.ARM64.route c.a.q.stream) records ∧
      YamuxStream.ARM64.Observed c.choose y.1 c.a.q.stream y.1 y.2.1 (YamuxStream.ARM64.route c.a.q.stream) records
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

end Libp2p.YamuxFrame.ARM64
