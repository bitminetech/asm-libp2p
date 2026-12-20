import Requirements.MplexFrameRISCV64Execution
noncomputable section

namespace Libp2p.MplexFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def Pair (c : Call) (p : Mapping) (x y : Record) : Stage → Prop
  | .code ev => Segment c.base c.caller x.1 ev x.2.1 ∧ Segment c.base c.caller y.1 ev y.2.1
  | .fail => ∃ a b, x.2.2 = some a ∧ y.2.2 = some b ∧
      MuxError.RISCV64.SameTrace (c.inner c.a.q.error) p a b
  | .find => ∃ trace, MuxFind.RISCV64.FirstReturn c.find c.findRet x.1 trace x.2.1 ∧
      MuxFind.RISCV64.FirstReturn c.find c.findRet y.1 trace y.2.1
  | .resolve => ∃ trace, StreamIndex.RISCV64.FirstReturn c.resolve.base c.resolve.stop x.1 trace x.2.1 ∧
      StreamIndex.RISCV64.FirstReturn c.resolve.base c.resolve.stop y.1 trace y.2.1
  | .reset => ∃ trace, MuxRst.RISCV64.FirstReturn (c.enqueue c.a.q.resets (c.a.q.header+5)).base (c.enqueue c.a.q.resets (c.a.q.header+5)).stop x.1 trace x.2.1 ∧
      MuxRst.RISCV64.FirstReturn (c.enqueue c.a.q.resets (c.a.q.header+5)).base (c.enqueue c.a.q.resets (c.a.q.header+5)).stop y.1 trace y.2.1
  | .create => StreamNew.RISCV64.Run (c.allocate c.a.q.stream) p x.1 x.2.1 ∧
      StreamNew.RISCV64.Run (c.allocate c.a.q.stream) p y.1 y.2.1
  | .closeFrame => MuxEndFrame.RISCV64.Run (c.endChild c.a.q.finish) p x.1 x.2.1 ∧
      MuxEndFrame.RISCV64.Run (c.endChild c.a.q.finish) p y.1 y.2.1

def Pairs (c : Call) (p : Mapping) : List Stage → Report → Report → Prop
  | [], [], [] => True
  | k::ks, x::xs, y::ys => Pair c p x y k ∧ Pairs c p ks xs ys
  | _, _, _ => False

def SameTrace (c : Call) (p : Mapping) (xs ys : Report) := Pairs c p (route c) xs ys

def PublicTraceClaim : Prop := ∀ c p s t, Entry c p s → Entry c p t →
  ∃ xs ys u v, Execution c p s xs u ∧ Execution c p t ys v ∧ SameTrace c p xs ys

end Libp2p.MplexFrame.RISCV64
