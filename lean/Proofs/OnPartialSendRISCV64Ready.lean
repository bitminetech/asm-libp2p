import Proofs.OnPartialSendRISCV64Changes
import Proofs.SlotRISCV64Steps
import Proofs.OnPartialSendRISCV64Branch
noncomputable section
namespace Libp2p.OnPartialSend.RISCV64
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

open SeenFind (AtByte)

theorem requestAt (e : Boundary c p s) (h : Delta p c.owned s t)
    (i : Nat) (hi : i+8 ≤ 296) :
    loadWord p t (c.request+word i) = loadWord p s (c.request+word i) := by
  apply mapped_equal
  intro j hj
  apply Delta.outside e h (fun _ a => a)
  apply Or.inr; apply Or.inl
  unfold word
  rw [address_offset]
  exact region_contains_offset _ e.requestValid _ (show i+j < 296 by omega)

theorem statePart (e : Boundary c p s) {i : Nat} (h : i+8 ≤ c.q.key.extent) {x : Address}
    (ha : AtByte (c.state+word i) 8 x) : c.stateMem.Contains x := by
  obtain ⟨⟨j,hj⟩,rfl⟩ := ha
  unfold word
  rw [address_offset]
  exact region_contains_offset _ e.stateValid _ (show i+j < c.q.key.extent by omega)

theorem readFixed (e : Boundary c p s) (i : Nat) (hi : i+8 ≤ 2008)
    (h : Delta p c.localMem.Contains s t) :
    loadWord p t (c.state+word i) = loadWord p s (c.state+word i) := by
  apply Delta.read e h (fun _ g => .inl g)
    (fun _ g => .inr (.inl (statePart e (Nat.le_trans hi (by have := e.valid.peers.startAfterHeader; have := e.valid.peers.inState; omega)) g)))
  exact fun _ g => e.disjoint _ (statePart e (Nat.le_trans hi (by have := e.valid.peers.startAfterHeader; have := e.valid.peers.inState; omega)) g)


theorem readHeader (e : Boundary c p s) (lt : index c.q < c.q.peers.count)
    (h : Delta p c.localMem.Contains s t) :
    loadWord p t (peerAddr c.state c.q) = c.q.header (row c.q) := by
  have he : peerAddr c.state c.q = c.state + word (row c.q) := by
    rw [peerAddr,peerWord,BitVec.add_comm (_ * _) _,row]
    unfold word Peer.stride
    rw [BitVec.ofNat_add,BitVec.ofNat_mul]; rfl
  have fits : row c.q + 8 ≤ c.q.key.extent := by
    have st := e.valid.peers.inState
    unfold row Peer.stride at *
    omega
  refine Eq.trans ?_ (e.inputs.header lt)
  rw [he]
  apply Delta.read e h (fun _ g => .inl g) (fun _ g => .inr (.inl (statePart e fits g)))
  exact fun _ g => e.disjoint _ (statePart e fits g)

end Libp2p.OnPartialSend.RISCV64
