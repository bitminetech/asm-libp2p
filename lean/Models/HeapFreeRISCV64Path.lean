import Models.HeapFreeRISCV64Contract

noncomputable section
namespace Libp2p.HeapFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def beginFree (c : Call) : List Observation :=
  [event c.base 0 (some (c.input,8)),event c.base 1]

def prepare (c : Call) (k : Block) : List Observation :=
  [event c.base 2 (some (c.state+word 1464,8)),event c.base 3,event c.base 4,
   event c.base 5,event c.base 6,event c.base 7 (some (c.state+word (c.q.start+k.pos),8)),
   event c.base 8,event c.base 9,event c.base 10 (some (c.state+word usage,8)),
   event c.base 11,event c.base 12 (some (c.state+word usage,8)),event c.base 13 (some (c.state+word 1472,8)),
   event c.base 14,event c.base 15,event c.base 16,
   event c.base 17,event c.base 18,event c.base 19]

def top (c : Call) : List Observation :=
  [event c.base 20,event c.base 21]

def probe (c : Call) (k : Block) : List Observation :=
  [event c.base 22,event c.base 23,event c.base 24 (some (c.state+word (c.q.start+k.buddy),8)),
   event c.base 25]

def leave (c : Call) : List Observation :=
  [event c.base 52,event c.base 53]


def detach (c : Call) (k : Block) : List Observation :=
  [event c.base 26 (some (c.state+word (c.q.start+k.buddy+8),8)),event c.base 27 (some (c.state+word (c.q.start+k.buddy+16),8)),event c.base 28 (some (c.state+word (c.q.start+k.buddy),8)),
   event c.base 29] ++
  (match c.q.prev k.buddy with
   | none => [event c.base 33 (some (c.state+word (head k.order),8))]
   | some x => [event c.base 30,event c.base 31 (some (c.state+word (c.q.start+x+8),8)),event c.base 32]) ++
  [event c.base 34] ++
  match c.q.next k.buddy with
  | none => []
  | some y => [event c.base 35,event c.base 36 (some (c.state+word (c.q.start+y+16),8))]

def choose (c : Call) (k : Block) :=
  if k.pos ≤ k.buddy then [event c.base 37] else [event c.base 37,event c.base 38]

def promote (c : Call) := [event c.base 39,event c.base 40,event c.base 41,
   event c.base 42]

def attach (c : Call) (k : Block) : List Observation :=
  [event c.base 43,event c.base 44 (some (c.state+word (head k.order),8)),event c.base 45 (some (c.state+word (c.q.start+k.pos),8)),
   event c.base 46 (some (c.state+word (c.q.start+k.pos+8),8)),event c.base 47 (some (c.state+word (c.q.start+k.pos+16),8)),event c.base 48] ++
  (match c.q.first k.order with
   | none => []
   | some y => [event c.base 49,event c.base 50 (some (c.state+word (c.q.start+y+16),8))]) ++ [event c.base 51 (some (c.state+word (head k.order),8))]

def walk (c : Call) : Chain → List Observation
  | .stop k => top c ++ (if k.order = c.q.top then [] else probe c k) ++ attach c k
  | .join k rest => top c ++ probe c k ++ detach c k ++ choose c k ++ promote c ++ walk c rest

def events (c : Call) :=
  beginFree c ++ (match c.q.block with
    | none => []
    | some k => prepare c k ++ walk c (chain c.q k)) ++ leave c

def Run (c : Call) (s t : Machine) := Segment c.base c.caller s (events c) t
end Libp2p.HeapFree.RISCV64
