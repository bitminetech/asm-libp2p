import Requirements.RpcMsgRISCV64Execution
import Models.RpcMsgRISCV64Events
import Models.RpcMsgRISCV64Decoder
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def Pair (c : Call) (p : Mapping) (es : List Observation) (x y : Record) : Stage → Prop
  | .code ev => Segment c.base c.caller x.1 ev x.2 ∧ Segment c.base c.caller y.1 ev y.2
  | .parsePacket => Decoding c p (c.a.q.bytes.length+1) 0 x.1 x.2 es ∧
      Decoding c p (c.a.q.bytes.length+1) 0 y.1 y.2 es
  | .digest f => Piece c p es x.1 x.2 (.digest f) ∧ Piece c p es y.1 y.2 (.digest f)
  | .find f => Piece c p es x.1 x.2 (.find f) ∧ Piece c p es y.1 y.2 (.find f)
  | .alloc f => Piece c p es x.1 x.2 (.alloc f) ∧ Piece c p es y.1 y.2 (.alloc f)

  | .penalty i => ∃ l, InvalidRun c p i x.1 x.2 l ∧ InvalidRun c p i y.1 y.2 l

def Pairs (c : Call) (p : Mapping) (es : List Observation) : List Stage → Report → Report → Prop
  | [], [], [] => True
  | k::ks, x::xs, y::ys => Pair c p es x y k ∧ Pairs c p es ks xs ys
  | _, _, _ => False

def PublicTraceClaim : Prop := ∀ c p s t, Entry c p s → Entry c p t →
  ∃ es xs ys u v, Execution c p s es xs u ∧ Execution c p t es ys v ∧ Pairs c p es (route c) xs ys

end Libp2p.RpcMsg.RISCV64
