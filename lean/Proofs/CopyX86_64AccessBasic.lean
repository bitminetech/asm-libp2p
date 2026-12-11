import Proofs.CopyX86_64Trace
import Models.CopyX86_64Access

namespace Libp2p.Copy.X86_64

open X86
open Libp2p.VarintPut.X86_64 (Observation observe)

theorem logEventsLength (steps : List Site) (s : Cpu) :
    (logEvents steps s).length = steps.length := by
  induction steps generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [logEvents, List.length_cons, ih]

theorem Run.logAppend {base : Val} {s t : Cpu} {front : List Site}
    (prefixRun : Run base front s t) (back : List Site) :
    logEvents (front ++ back) s = logEvents front s ++ logEvents back t := by
  induction prefixRun with
  | refl => rfl
  | next first rest ih =>
    cases first
    simp only [List.cons_append, logEvents, ih]

theorem Run.logPC {base : Val} {s t : Cpu} {steps : List Site}
    (run : Run base steps s t) :
    (logEvents steps s).map (fun e => (e.pc, e.width)) =
      steps.map (fun i => (sitePC base i, instructions[i.val]!.len)) := by
  induction run with
  | refl => rfl
  | next first rest ih =>
    cases first with
    | exec pc _ _ =>
      have atSite (u : Cpu) (k : Instr) :
          ((observe u k).pc, (observe u k).width) = (u.rip, k.len) := by
        unfold observe
        split <;> rfl
      simp only [logEvents, List.map_cons, atSite, pc, ih]


end Libp2p.Copy.X86_64
