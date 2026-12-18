import Proofs.OnPartialSendRISCV64Ready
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



theorem peerLoad (e : Boundary c p s) :
    loadWord p (located c p s) (c.frame+40) = peer c.q :=
  (readLater e _ 40 48 (by decide) (by decide) (ok48 c) _).trans
    ((readLater e _ 40 56 (by decide) (by decide) (ok56 c) _).trans
      (latest e _ (ok40 c) _))

theorem slotLoad (e : Boundary c p s) :
    loadWord p (ready c p s) (c.frame+56) = slotOffset c.q := by
  have first : loadWord p (cached c p s) (c.frame+56) = slotOffset c.q :=
    latest e _ (ok56 c) _
  unfold ready
  split
  · exact first
  refine Eq.trans ?_ first
  apply preserved e (ok48 c) (fun _ h => .inl (framePart e (i:=56) (by decide) h))
  rintro _ ⟨⟨k,hk⟩,rfl⟩ ⟨⟨l,hl⟩,eq⟩
  bv_omega

theorem membershipLoad (e : Boundary c p s) (good : connected c.q) (hit : found c.q)
    (st : Delta p c.localMem.Contains s t) :
    loadWord p t (topicAddr c.state c.q) = c.q.membership := by
  have hr := ((connectedIff e.valid).mp good).1
  have ht := topicBound hit
  have room := PeerTopicAt.recordFits e.valid.matrix hr ht
  let j := PeerTopicAt.slotOffset c.q.matrix c.q.key.entries.length (index c.q) (topic c.q).toNat
  have addr : topicAddr c.state c.q = c.state + word j := by
    unfold topicAddr j PeerTopicAt.slotOffset PeerTopicAt.recordSize
    rw [peerWord,Nat.add_comm c.q.matrix]
    simp only [word,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  have fits : j+8 ≤ c.q.key.extent := by unfold j; unfold PeerTopicAt.recordSize at room; omega
  refine Eq.trans ?_ (e.inputs.membership good hit)
  rw [addr]
  apply Delta.read e st (fun _ g => .inl g) (fun _ g => .inr (.inl (statePart e fits g)))
  exact fun _ g => e.disjoint _ (statePart e fits g)

end Libp2p.OnPartialSend.RISCV64
