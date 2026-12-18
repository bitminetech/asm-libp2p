import Proofs.PeerRISCV64Equal
import Proofs.OnOpenStreamRISCV64Stages
noncomputable section
namespace Libp2p.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

open SeenFind (AtByte)


local instance searchPlace : Peer.RISCV64.Placement := peerPlacement

theorem lookupCall (e : Boundary c p s) (h : Stable p s t) (args : lookupArgs c p s t) :
    ∃ u, Piece c p t u .lookup ∧ Live c p s u 10 ∧ Searched c p s u ∧
      u.regs.get? .x2 = some c.frame := by
  have entry := e.lookupEntry t h args
  have mem := args.2.2
  have key : c.lookup.initialWord p t = c.q.handle := by
    change loadWord p t (c.request+16) = _
    rw [sameRead p mem]
    exact (requestAt e (ownedChange e (savedRest e)) 16 (by decide)).trans e.inputs.handle
  have data : ∀ j, j < c.q.peers.count → loadWord p t (c.state+word (c.q.peers.start+j*184)) =
      c.q.headers (c.q.peers.start+j*184) := by
    intro j hj
    have g := e.valid.peers.inState
    unfold Peer.stride at g
    rw [sameRead p mem]
    exact (savedState e _ (by omega)).trans (e.inputs.headers _ hj)
  have value : Peer.RISCV64.result c.lookup p t = peer c.q := by
    unfold Peer.RISCV64.result
    rw [key]
    exact peerRead (fun i => loadWord p t (c.state+word i)) data
  obtain ⟨u,run,stable,pc,_,sp,_,out,away⟩ := Peer.RISCV64.traced_execution entry
  have frame : Stable p t u := ⟨fun r hr => stable.registers r (by cases r <;> first | rfl | contradiction),
    stable.tags,stable.effects,stable.cycles,stable.choices,stable.ordinary⟩
  have f : Searched c p s u := by
    refine ⟨out.trans value,?_⟩
    intro a ha
    rw [away a ha,mem]
  exact ⟨u,⟨entry,key,data,run.serial⟩,nextLive e (h.trans frame) (lookupRest e f) pc,f,sp⟩

end Libp2p.OnOpenStream.RISCV64
