import Models.ZeroX86_64
import Models.VarintPutX86_64

namespace Libp2p.Zero.X86_64

open X86
open Libp2p.VarintPut.X86_64 (Observation observe)

abbrev Peer := Val × BitVec 8

def Spares (w : Peer) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p, n) → ∀ i < n, p + BitVec.ofNat 64 i ≠ w.1) ∧
  (∀ p n, o.write = some (p, n) → ∀ i < n, w.1 ≠ p + BitVec.ofNat 64 i)

def SparesImage (base : Val) (w : Peer) : Prop :=
  ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1

inductive Observed (base stop : Val) : List Site → List Observation → Cpu → Cpu → Prop where
  | done (s : Cpu) : s.rip = stop → Observed base stop [] [] s s
  | next {i s t tail events} :
      s.rip = sitePC base i → s.ms = none → s.rip ≠ stop →
      fetch base s = some instructions[i.val]! →
      Observed base stop tail events (step instructions[i.val]! s) t →
      Observed base stop (i :: tail) (observe s instructions[i.val]! :: events) s t

def applyPeers (s : Cpu) (writes : List Peer) : Cpu :=
  writes.foldl (fun state w => {state with mem := state.mem.write w.1 w.2}) s

inductive Scheduled (base stop : Val) : List (List Peer) → List Site → List Observation → Cpu → Cpu → Prop where
  | done (s : Cpu) (last : List Peer) : s.rip = stop →
      Scheduled base stop [last] [] [] s (applyPeers s last)
  | next {s u t : Cpu} {first : List Peer} {later : List (List Peer)} {i : Site}
      {tail : List Site} {events : List Observation} :
      u = applyPeers s first →
      u.rip = sitePC base i → u.ms = none → u.rip ≠ stop →
      fetch base u = some instructions[i.val]! →
      Scheduled base stop later tail events (step instructions[i.val]! u) t →
      Scheduled base stop (first :: later) (i :: tail) (observe u instructions[i.val]! :: events) s t

def logEvents : List Site → Cpu → List Observation
  | [], _ => []
  | i :: rest, s => observe s instructions[i.val]! ::
      logEvents rest (step instructions[i.val]! s)


end Libp2p.Zero.X86_64

namespace Libp2p.Zero.X86_64

open X86
open Libp2p.VarintPut.X86_64 (Observation)

abbrev Access := Bool × Val × Nat

def Observation.data (o : Observation) : List Access :=
  (o.read.toList.map fun p => (false, p)) ++ (o.write.toList.map fun p => (true, p))

def dataLog (sites : List Site) (s : Cpu) : List Access :=
  (logEvents sites s).flatMap Observation.data

end Libp2p.Zero.X86_64
