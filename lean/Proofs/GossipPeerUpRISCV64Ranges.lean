import Proofs.GossipPeerUpRISCV64Branch
import Proofs.GossipPeerUpRISCV64Stack
noncomputable section
namespace Libp2p.GossipPeerUp.RISCV64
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

theorem stateFit (v : Valid c.q) : 2008 ≤ c.q.extent := by
  obtain ⟨_,l,r⟩ := v.size
  omega

theorem peerBound (v : Valid c.q) : (peer c.q).toNat + 184 ≤ c.q.extent := by
  have t : (peer c.q).toNat ≤ c.q.peers + c.q.index * 184 := by
    simp only [peer,word,BitVec.toNat_ofNat]; exact Nat.mod_le _ _
  have lt := v.peer
  have h := v.size.2.2
  omega

theorem peerAligned (v : Valid c.q) : (peer c.q).toNat % 8 = 0 := by
  have align := v.size.1
  simp only [peer,word,BitVec.toNat_ofNat]
  omega

theorem rowAddress (p a : Word) (i : Nat) : p+a+word i = p+word (a.toNat + i) := by
  simp [word,BitVec.ofNat_add,BitVec.add_assoc]

theorem stackWrite (i : Nat) (ha : i % 8 = 0) (hi : i+8 ≤ 112) :
    c.writable (c.frame+word i) := .inl ⟨i,ha,hi,rfl⟩

theorem baseWrite (e : Boundary c p s) (i : Nat) (h : i % 8 = 0) (hi : i+8 ≤ 2008) :
    c.writable (c.state+word i) :=
  .inr ⟨i,⟨h,Nat.le_trans hi (stateFit e.valid)⟩,rfl⟩

theorem peerWrite (e : Boundary c p s) (i : Nat) (ha : i % 8 = 0) (hi : i+8 ≤ 184) :
    c.writable (c.state+peer c.q+word i) := by
  refine .inr ⟨(peer c.q).toNat + i,⟨?_,?_⟩,rowAddress _ _ _⟩
  · have := peerAligned e.valid; omega
  · have := peerBound e.valid; omega

theorem peerPart (e : Boundary c p s) (i : Nat) (hi : i+8 ≤ 184) {x : Word}
    (h : AtByte (c.state+peer c.q+word i) 8 x) : c.stateMem.Contains x := by
  rw [rowAddress] at h
  exact statePart e (by have := peerBound e.valid; omega) h

theorem packet (e : Boundary c p s) (d : Delta p c.rest (spills c p s) t)
    (i : Nat) (lo : 48 ≤ i) (hi : i+8 ≤ 112) (ha : i % 8 = 0) (v : Word) :
    Delta p c.rest (spills c p s) (storeWord p t (c.frame+word i) v) :=
  Delta.set e d (stackWrite i ha hi) (fun _ h => .inl (tailPart lo hi h)) v


end Libp2p.GossipPeerUp.RISCV64
