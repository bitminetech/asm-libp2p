import Models.GossipPeerDownARM64
import Requirements.MeshRemoveARM64Equal

namespace Libp2p.GossipPeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)

abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
def accesses (s : State) (i : Instr) : List Access :=
  match i with
  | .ldrSimd .D64 _ mode => [.read (evalAddrMode s mode).1 8]
  | .strSimd .D64 _ mode => [.write (evalAddrMode s mode).1 8]
  | .stp .W64 _ _ mode =>
    let a := (evalAddrMode s mode).1
    [.write a 8, .write (a+8) 8]
  | _ => PeerRelease.ARM64.accesses s i

def grant (s : State) (i : Instr) : Prop :=
  match i with
  | .ldrSimd .D64 _ mode => s.mem.canRead (evalAddrMode s mode).1 8 = true
  | .strSimd .D64 _ mode => s.mem.canWrite (evalAddrMode s mode).1 8 = true
  | .stp .W64 _ _ mode =>
    let a := (evalAddrMode s mode).1
    s.spAligned = true ∧ s.mem.canWrite a 8 = true ∧ s.mem.canWrite (a+8) 8 = true
  | .ldp .W64 false _ _ _ => s.spAligned = true ∧ PeerRelease.ARM64.permitted s i
  | _ => PeerRelease.ARM64.permitted s i

inductive Segment (b : Word) : State → List Observation → State → Prop
  | stop (s) : Segment b s [] s
  | step {s t : State} {es : List Observation} (i : Fin 53)
      (pc : s.pc = b + BitVec.ofNat 64 (4*i.val))
      (live : s.status = .Running)
      (fetched : (program b).fetchMem s.mem s.pc = some instructions[i.val])
      (permitted : grant s instructions[i.val])
      (rest : Segment b ((program b).evalInst instructions[i.val] s) es t) :
      Segment b s ((s.pc, accesses s instructions[i.val]) :: es) t


end Libp2p.GossipPeerDown.ARM64
