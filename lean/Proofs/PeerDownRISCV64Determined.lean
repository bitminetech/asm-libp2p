import Proofs.PeerDownRISCV64Bounds
noncomputable section
namespace Libp2p.PeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




variable {d f : Checkpoints} {plan : Plan} {xs : DropTrace}

theorem jobMatch (value : Value p c s d u) (room : ShellEvent.Fits c.a.q.action) :
    Copy.RISCV64.readCopyJob p d.job c.work = jobWords c.a := by
  have h := value.2.2.2.1.2.2.2.2
  rw [if_pos room] at h
  exact h.2.2.2.2.2.2.1

theorem bounded (e : Boundary c p s) (value : Value p c s d u)
    (nested : Nested p c plan d) (gb : GossipPeerDown.RISCV64.Bounded c.gossip xs plan) :
    Bounded p c xs plan d := by
  obtain ⟨_,_,⟨entry,_,copy⟩,release⟩ := nested
  refine ⟨localBound,gb,?_,?_,?_⟩
  · obtain ⟨_,_,bound,_⟩ := ActionReserve.RISCV64.equal.termination _ _ _ _ _ _ _ entry
    exact Nat.le_trans bound (of_decide_eq_true rfl)
  · intro room
    obtain ⟨_,_,_,bound⟩ := Copy.RISCV64.equal.termination _ _ _ _ _ _ _ _ (copy room).1
    rw [jobMatch value room] at bound
    have cnt : (jobWords c.a).count.toNat = c.a.q.id.length :=
      congrArg Copy.Job.count (decodeJob e.geometry)
    rw [cnt] at bound
    rw [jobMatch value room]
    omega
  · intro no
    obtain ⟨_,_,bound,_⟩ := PeerRelease.RISCV64.equal.termination _ _ _ _ _ _ _ _ (release no).1
    omega

theorem determined (_e : Boundary c p s)
    (one : Execution p c s xs plan d u) (nested : Nested p c plan d)
    {ys : DropTrace} {other : Plan} (two : Execution p c s ys other f t) :
    t = u := by
  obtain ⟨l1,g1,n1,c1⟩ := one
  obtain ⟨l2,g2,n2,c2⟩ := two
  obtain ⟨entry,_,ports,close⟩ := nested
  have eq := segment_unique l1 l2 rfl
  rw [← eq] at g2
  obtain ⟨_,_,_,_,_,_,_,_,_,unique⟩ := GossipPeerDown.RISCV64.verified entry
  have same := (unique _ _ _ g1).trans (unique _ _ _ g2).symm
  rw [← same] at n2
  have next := publishUnique ports n1 n2
  rw [← next] at c2
  exact (closeUnique close c1 c2).symm


end Libp2p.PeerDown.RISCV64
