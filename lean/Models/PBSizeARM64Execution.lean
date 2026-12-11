import Models.PBSizeARM64
import Models.VarintLengthARM64
import Reference.PBSize

namespace Libp2p.PBSize.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites)

/-- An instruction fetch from a known site of the resident leaf. -/
inductive StepAt (p : Program) (base : BitVec 64) (index : Fin 23) : State → State → Prop where
  | exec {s : State}
      (pc : s.pc = base + BitVec.ofNat 64 (4 * index.val))
      (running : s.status = .Running)
      (fetched : p.fetchMem s.mem s.pc = some (instructions[index.val]'index.isLt)) :
      StepAt p base index s (p.evalInst (instructions[index.val]'index.isLt) s)

inductive Run (p : Program) (base : BitVec 64) : List (Fin 23) → State → State → Prop where
  | refl (s : State) : Run p base [] s s
  | step {i trail s t final} : StepAt p base i s t → Run p base trail t final →
      Run p base (i :: trail) s final

def loopSite (first : Bool) (offset : Fin 5) : Fin 23 :=
  ⟨(if first then 6 else 11) + offset.val, by cases first <;> simp <;> omega⟩

def loopPath (first : Bool) (n : Nat) : List (Fin 23) :=
  (List.replicate n [loopSite first 0, loopSite first 1, loopSite first 2, loopSite first 3,
    loopSite first 4]).flatten ++ [loopSite first 0, loopSite first 1]

def finishPath (over : Bool) : List (Fin 23) :=
  if over then [16, 17, 21, 22] else [16, 17, 18, 19, 20]

def callPath (field length : UInt64) : List (Fin 23) :=
  [0, 1, 2, 3, 4, 5] ++ loopPath true (VarintLength.reference (key field) - 1) ++
    loopPath false (VarintLength.reference length - 1) ++ finishPath (decide (2^64 ≤ size field length))

def outsideWord (p a : BitVec 64) : Prop :=
  ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ a

def dataAddress (s : State) (site : Fin 23) : Option (BitVec 64) :=
  if site = 0 then some (s.readReg64 .x0)
  else if site = 1 then some (s.readReg64 .x1)
  else if site = 18 then some (s.readReg64 .x2) else none

def sitePC (base : BitVec 64) (site : Fin 23) : BitVec 64 :=
  base + BitVec.ofNat 64 (4 * site.val)

def StableFrame (s t : State) : Prop :=
  ambient t = ambient s ∧ t.readReg64 .x1 = s.readReg64 .x1 ∧
  t.readReg64 .x2 = s.readReg64 .x2 ∧
  ∀ r : BitVec 5, 7 ≤ r.toNat → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

/-- The finite trace retains the concrete machine step and its data access. -/
inductive Observed (base : BitVec 64) : List (Fin 23 × Option (BitVec 64)) → State → State → Prop where
  | refl (s : State) : Observed base [] s s
  | step {i s t final trail} :
      StepAt (program base) base i s t → Observed base trail t final →
      Observed base ((i, dataAddress s i) :: trail) s final

def publicTrace (s : State) (sites : List (Fin 23)) : List (Fin 23 × Option (BitVec 64)) :=
  sites.map fun site => (site, dataAddress s site)

def Safe (base : BitVec 64) (trace : List (Fin 23 × Option (BitVec 64))) (a : BitVec 64) : Prop :=
  (∀ event ∈ trace, ∀ j : Fin 4, sitePC base event.1 + BitVec.ofNat 64 j.val ≠ a) ∧
  (∀ event ∈ trace, ∀ p, event.2 = some p → outsideWord p a)

inductive Interleaves (base : BitVec 64) : List (Fin 23 × Option (BitVec 64)) →
    List (List (BitVec 64 × BitVec 8)) → State → State → Prop where
  | done (s : State) (peer : List (BitVec 64 × BitVec 8)) :
      Interleaves base [] [peer] s (applyStateWrites s peer)
  | next {s t final i trail schedule} (peer : List (BitVec 64 × BitVec 8))
      (cpu : StepAt (program base) base i (applyStateWrites s peer) t)
      (tail : Interleaves base trail schedule t final) :
      Interleaves base ((i, dataAddress (applyStateWrites s peer) i) :: trail) (peer :: schedule) s final

end Libp2p.PBSize.ARM64
