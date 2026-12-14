import Requirements.PeerFindX86_64Call

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

/-- The wrapper and both called routines retire one instruction at a time.
A peer may run even between the instructions of a nested call. -/
inductive Retired (base : Val) : Observation → Cpu → Cpu → Prop where
  | wrapper (i : Fin offsets.length) {s : Cpu}
      (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none) (loaded : fetch base s = some instructions[i.val]!) :
      Retired base (observe s instructions[i.val]!) s (step instructions[i.val]! s)
  | inner {e s t} (one : ByteComparison.X86_64.ObservedStep (compareAt base) e s t) :
      Retired base e s t

inductive Execution (base : Val) : List Observation → Cpu → Cpu → Prop where
  | done (s : Cpu) : Execution base [] s s
  | next {e es s t u} (one : Retired base e s t) (rest : Execution base es t u) :
      Execution base (e :: es) s u

def SparesCode (base : Val) (w : Peer) : Prop :=
  (∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1) ∧
    ByteComparison.X86_64.SparesCode (compareAt base) w

inductive Scheduled (base : Val) : List (List Peer) → List Observation → Cpu → Cpu → Prop where
  | done (s : Cpu) (last : List Peer) : Scheduled base [last] [] s (applyStateWrites s last)
  | next {s t u : Cpu} {first : List Peer} {later : List (List Peer)} {e es}
      (one : Retired base e (applyStateWrites s first) t)
      (rest : Scheduled base later es t u) :
      Scheduled base (first :: later) (e :: es) s u

end Libp2p.PeerFind.X86_64
