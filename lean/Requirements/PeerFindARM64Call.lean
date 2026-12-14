import Models.PeerFindARM64
import Requirements.ByteComparisonARM64Equal

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event DataAccess)

def accessAt (s : State) (instruction : Instr) : List DataAccess :=
  match instruction with
  | .stp .W64 _ _ mode =>
    let address := (evalAddrMode s mode).1
    [⟨address, 8, true⟩, ⟨address + 8, 8, true⟩]
  | .ldp .W64 _ _ _ mode =>
    let address := (evalAddrMode s mode).1
    [⟨address, 8, false⟩, ⟨address + 8, 8, false⟩]
  | .ldr _ width _ _ mode => [⟨(evalAddrMode s mode).1, width.bytes, false⟩]
  | .str width _ mode => [⟨(evalAddrMode s mode).1, width.bytes, true⟩]
  | _ => []

def granted (s : State) (instruction : Instr) : Prop :=
  (∀ access ∈ accessAt s instruction,
    (if access.write then s.mem.canWrite access.address access.count
     else s.mem.canRead access.address access.count) = true) ∧
  (match instruction with
   | .stp .W64 _ _ mode | .ldp .W64 _ _ _ mode | .ldr _ _ _ _ mode | .str _ _ mode =>
     mode.baseReg = .sp → s.spAligned = true
   | _ => True)

inductive Run (base : Address) : List Event → State → State → Prop
  | done (s : State) : Run base [] s s
  | wrapper {s t : State} {tail : List Event} (index : Fin words.length)
      (pc : s.pc = site base index)
      (live : s.status = .Running)
      (loaded : (program base).fetchMem s.mem s.pc = some instructions[index.val]!)
      (grant : granted s instructions[index.val]!)
      (rest : Run base tail ((program base).evalInst instructions[index.val]! s) t) :
      Run base ((s.pc, accessAt s instructions[index.val]!) :: tail) s t
  | comparator {s t final : State} {events tail : List Event}
      (entry : ByteComparison.ARM64.Entry (compareAt base) s)
      (link : s.readReg64 .lr = resume base)
      (inner : ByteComparison.ARM64.Run (compareAt base) events s t)
      (rest : Run base tail t final) :
      Run base (events ++ tail) s final

end Libp2p.PeerFind.ARM64
