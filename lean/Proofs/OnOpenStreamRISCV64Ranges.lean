import Proofs.OnOpenStreamAllocation
import Proofs.OnOpenStreamRISCV64Branch
import Proofs.OnOpenStreamRISCV64Stack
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

theorem stateFit (v : Valid c.q) : 2008 ≤ c.q.extent := by
  have l := v.peers.startAfterHeader
  have r := v.peers.inState
  omega

theorem rowAddress (p a : Word) (i : Nat) : p+a+word i = p+word (a.toNat + i) := by
  simp [word,BitVec.ofNat_add,BitVec.add_assoc]

theorem stackWrite (i : Nat) (ha : i % 8 = 0) (hi : i+8 ≤ 128) :
    c.writable (c.frame+word i) := .inl ⟨i,ha,hi,rfl⟩

theorem baseWrite (e : Boundary c p s) (i : Nat) (h : i % 8 = 0) (hi : i+8 ≤ 2008) :
    c.writable (c.state+word i) :=
  .inr (.inr ⟨i,⟨h,Nat.le_trans hi (stateFit e.valid)⟩,rfl⟩)

theorem peerWrite (e : Boundary c p s) (nz : peer c.q ≠ 0) :
    c.writable (c.state+peer c.q+8) := by
  obtain ⟨a,b⟩ := peerRange e.valid nz
  exact .inr (.inr ⟨(peer c.q).toNat+8,⟨by omega,by omega⟩,rowAddress _ _ 8⟩)

theorem connWrite (e : Boundary c p s) (nz : peer c.q ≠ 0) :
    c.writable (c.state+conn c.q) := by
  obtain ⟨a,b⟩ := connRange e.valid nz
  exact .inr (.inr ⟨(conn c.q).toNat,⟨a,by omega⟩,by simp [word]⟩)

theorem packet (e : Boundary c p s) (d : Delta p c.rest (spills c p s) t)
    (i : Nat) (lo : 40 ≤ i) (hi : i+8 ≤ 128) (ha : i % 8 = 0) (v : Word) :
    Delta p c.rest (spills c p s) (storeWord p t (c.frame+word i) v) :=
  Delta.set e d (stackWrite i ha hi) (fun _ h => .inl (tailPart lo hi h)) v


end Libp2p.OnOpenStream.RISCV64
