import Models.ScoreDeliveryRISCV64Contract

noncomputable section
namespace Libp2p.ScoreDelivery.RISCV64
open Discv5.RISCV64.LinuxRAM


def orderedPath (c : Call) (a x cap : Word) :=
  [event c.base 51, event c.base 52, event c.base 53, event c.base 54, event c.base 55, event c.base 56, event c.base 57] ++ if less cap x then [event c.base 58 (some (a,8)), event c.base 59] else []

def nanPath (c : Call) (a cap : Word) :=
  [event c.base 60, event c.base 61] ++ (if signaling cap then [event c.base 62, event c.base 63] else []) ++ [event c.base 64, event c.base 65, event c.base 66, event c.base 67 (some (a,8))]

def path (c : Call) (a x cap : Word) :=
  [event c.base 48] ++ if nan cap then nanPath c a cap else
    [event c.base 49, event c.base 50] ++ if nan x then [] else orderedPath c a x cap

def suffix (c : Call) (a old cap : Word) :=
  reload c a ++ path c a (increase .riscv64 old).1 cap

def count (c : Call) (p : Mapping) (a old cap : Word) (s : Machine) (xs : Trace) (t : Machine) :=
  ∃ v w, Segment c.base c.caller s (invoke c) v ∧
    BehaviourPenalty.RISCV64.Run (c.child a) p v xs w ∧
    Segment c.base c.caller w (suffix c a old cap) t

def firstRun (c : Call) (p : Mapping) (s : Machine) (xs : Trace) (t : Machine) :=
  if c.q.first = 0 then t = s ∧ xs = [] else ∃ v,
    Segment c.base c.caller s (firstPrep c) v ∧ count c p c.firstPtr c.q.firstCount c.q.firstCap v xs t

def meshRun (c : Call) (p : Mapping) (s : Machine) (xs : Trace) (t : Machine) :=
  if inMesh c.q then ∃ v w, Segment c.base c.caller s (meshPrep c) v ∧
    count c p c.meshPtr c.q.meshCount c.q.meshCap v xs w ∧ Segment c.base c.caller w (testMesh c) t else t = s ∧ xs = []

def Run (c : Call) (p : Mapping) (s : Machine) (xs ys : Trace) (t : Machine) :=
  ∃ v, Segment c.base c.caller s (visits c) v ∧
    if active c.q then ∃ d f g h, Segment c.base c.caller v (start c) d ∧ firstRun c p d xs f ∧
      Segment c.base c.caller f (testMesh c) g ∧ meshRun c p g ys h ∧ Segment c.base c.caller h (epilogue c) t
    else t = v ∧ xs = [] ∧ ys = []

def events (c : Call) :=
  visits c ++ if active c.q then
    start c ++ (if c.q.first = 0 then [] else firstPrep c ++ invoke c ++ suffix c c.firstPtr c.q.firstCount c.q.firstCap) ++
    testMesh c ++ (if inMesh c.q then meshPrep c ++ invoke c ++ suffix c c.meshPtr c.q.meshCount c.q.meshCap ++ testMesh c else []) ++ epilogue c
  else []

end Libp2p.ScoreDelivery.RISCV64
