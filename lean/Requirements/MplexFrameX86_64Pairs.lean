import Requirements.MplexFrameX86_64Execution
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)



def Pair (rights : Rights) (c : Call) (x y : Record) : Stage → Prop
  | .code ev => Segment rights c.base x.1 ev x.2.1 ∧ Segment rights c.base y.1 ev y.2.1
  | .fail => ∃ a b, x.2.2 = some a ∧ y.2.2 = some b ∧
      MuxError.X86_64.SameTrace rights (c.inner c.a.q.error) a b
  | .find => MuxFind.X86_64.events c.find x.1 (query c.a.q) =
      MuxFind.X86_64.events c.find y.1 (query c.a.q)
  | .resolve => StreamIndex.X86_64.callTrace c.slotIndex x.1 = StreamIndex.X86_64.callTrace c.slotIndex y.1
  | .reset => MuxRst.X86_64.callTrace c.reset x.1 c.a.q.resets = MuxRst.X86_64.callTrace c.reset y.1 c.a.q.resets
  | .create =>
      (StreamNew.X86_64.stages c.a.q.stream).map (StreamNew.X86_64.event c.create x.1 c.a.q.stream) =
        (StreamNew.X86_64.stages c.a.q.stream).map (StreamNew.X86_64.event c.create y.1 c.a.q.stream) ∧
      StreamNew.X86_64.lookupTrace c.create x.1 c.a.q.stream =
        StreamNew.X86_64.lookupTrace c.create y.1 c.a.q.stream
  | .closeFrame =>
      MuxEndFrame.X86_64.entry c.finishFrame x.1 c.a.q.finish =
        MuxEndFrame.X86_64.entry c.finishFrame y.1 c.a.q.finish ∧
      MuxEndFrame.X86_64.exitPath c.finishFrame x.1 = MuxEndFrame.X86_64.exitPath c.finishFrame y.1 ∧
      ∃ records, MuxEndFrame.X86_64.Traced rights c.finishFrame x.1 x.2.1 c.a.q.finish records ∧
        MuxEndFrame.X86_64.Traced rights c.finishFrame y.1 y.2.1 c.a.q.finish records

def Pairs (rights : Rights) (c : Call) : List Stage → Report → Report → Prop
  | [], [], [] => True
  | k::ks, x::xs, y::ys => Pair rights c x y k ∧ Pairs rights c ks xs ys
  | _, _, _ => False

def SameTrace (rights : Rights) (c : Call) (xs ys : Report) := Pairs rights c (route c) xs ys

def PublicTraceClaim : Prop := ∀ rights c s t, Entry rights c s → Entry rights c t →
  ∃ xs ys u v, Execution rights c s xs u ∧ Execution rights c t ys v ∧ SameTrace rights c xs ys

end Libp2p.MplexFrame.X86_64
