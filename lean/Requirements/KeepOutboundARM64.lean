import Models.KeepOutboundARM64
import Reference.KeepOutbound
import Requirements.ListOutboundARM64

namespace Libp2p.KeepOutbound.ARM64

open Arm64


abbrev Access := ListOutbound.ARM64.Access

def pairBytes : RegWidth → Nat
  | .W32 => 4
  | .W64 => 8

def observe (s : State) : Instr → Access
  | .ldp width _ _ _ mode => (s.pc, some ⟨(evalAddrMode s mode).1, 2 * (pairBytes width), false⟩)
  | .stp width _ _ mode => (s.pc, some ⟨(evalAddrMode s mode).1, 2 * (pairBytes width), true⟩)
  | instruction => ListOutbound.ARM64.observe s instruction

def granted (s : State) : Instr → Prop
  | .ldp width _ _ _ mode =>
    let address := (evalAddrMode s mode).1
    s.mem.canRead address (pairBytes width) = true ∧
      s.mem.canRead (address + BitVec.ofNat 64 (pairBytes width)) (pairBytes width) = true
  | .stp width _ _ mode =>
    let address := (evalAddrMode s mode).1
    s.mem.canWrite address (pairBytes width) = true ∧
      s.mem.canWrite (address + BitVec.ofNat 64 (pairBytes width)) (pairBytes width) = true
  | instruction => ListOutbound.ARM64.granted s instruction

def Located (base pc : Address) (inst : Instr) : Prop :=
  (∃ i : Fin words.length, pc = atSite base i.val ∧ instructions[i.val]! = inst) ∨
  (∃ i : ListOutbound.ARM64.Site, pc = ListOutbound.ARM64.atSite (outboundBase base) i ∧
    ∃ j : ListOutbound.ARM64.Site, ListOutbound.ARM64.instructions[j.val]! = inst)

inductive Retires (base : Address) : List Access → State → State → Prop where
  | done (s : State) : Retires base [] s s
  | step {s u : State} {trace : List Access} {inst : Instr}
      (running : s.status = .Running)
      (fetched : (program base).fetchMem s.mem s.pc = some inst)
      (site : Located base s.pc inst)
      (allowed : granted s inst)
      (tail : Retires base trace ((program base).evalInst inst s) u) :
      Retires base (observe s inst :: trace) s u

end Libp2p.KeepOutbound.ARM64
