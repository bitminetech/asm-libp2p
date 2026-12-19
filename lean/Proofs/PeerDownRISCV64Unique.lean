import Proofs.PeerDownRISCV64Notify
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




theorem actionUnique (entry : ShellEvent.RISCV64.Boundary p s (c.base-79920) c.a.actions c.work (c.base+64) c.a.q.action)
    (one : ActionReserve.RISCV64.Run s t (c.base-79920) c.a.actions c.work (c.base+64) c.a.q.action) (two : ActionReserve.RISCV64.Run s u (c.base-79920) c.a.actions c.work (c.base+64) c.a.q.action) :
    t = u := by
  obtain ⟨_,_,_,uniq,_⟩ := ActionReserve.RISCV64.equal.termination _ _ _ _ _ _ _ entry
  exact (uniq _ _ one).1.trans (uniq _ _ two).1.symm

theorem releaseUnique (entry : PeerRelease.RISCV64.Boundary p s (c.base-57904) c.work c.a.child.cell c.a.peer (c.base+284) c.a.q.release)
    (one : PeerRelease.RISCV64.Run s t (c.base-57904) c.work c.a.child.cell c.a.peer (c.base+284) c.a.q.release) (two : PeerRelease.RISCV64.Run s u (c.base-57904) c.work c.a.child.cell c.a.peer (c.base+284) c.a.q.release) :
    t = u := by
  obtain ⟨_,_,_,uniq,_⟩ := PeerRelease.RISCV64.equal.termination _ _ _ _ _ _ _ _ entry
  exact (uniq _ _ one).1.trans (uniq _ _ two).1.symm

theorem copyUnique (one : Copy.RISCV64.Serial (c.base-81344) c.work c.a.source c.a.target (c.base+164) p s t)
    (two : Copy.RISCV64.Serial (c.base-81344) c.work c.a.source c.a.target (c.base+164) p s u) : t = u := by
  obtain ⟨_,h,_⟩ := one.2
  obtain ⟨_,g,_⟩ := two.2
  exact (h.unique g).2

theorem publishUnique {m r a v w m' r' a' v' w' : Machine}
    (entry : PublishEntry p c m w)
    (one : PublishRun p c s m r a v w t)
    (two : PublishRun p c s m' r' a' v' w' u) : t = u := by
  obtain ⟨p1,q1,g1⟩ := one
  obtain ⟨p2,q2,g2⟩ := two
  cases segment_unique p1 p2 rfl
  cases actionUnique (c:=c) entry.1 q1 q2
  by_cases fit : ShellEvent.Fits c.a.q.action
  · rw [if_pos fit] at g1 g2
    obtain ⟨r1,s1,t1,h1⟩ := g1
    obtain ⟨r2,s2,t2,h2⟩ := g2
    cases segment_unique r1 r2 rfl
    cases segment_unique s1 s2 rfl
    cases segment_unique t1 t2 rfl
    exact copyUnique (c:=c) h1 h2
  · rw [if_neg fit] at g1 g2
    exact segment_unique g1.1 g2.1 rfl

theorem closeUnique {a b m z a' b' m' z' : Machine}
    (entry : CloseEntry p c m)
    (one : CloseRun p c s a b m z t)
    (two : CloseRun p c s a' b' m' z' u) : t = u := by
  obtain ⟨p1,q1,g1,r1⟩ := one
  obtain ⟨p2,q2,g2,r2⟩ := two
  cases segment_unique p1 p2 rfl
  cases segment_unique q1 q2 rfl
  have same : z = z' := by
    by_cases keep : retained c.a.q
    · rw [if_pos keep] at g1 g2
      exact segment_unique g1.2 g2.2 rfl
    · rw [if_neg keep] at g1 g2
      cases segment_unique g1.1 g2.1 rfl
      exact releaseUnique (c:=c) (entry keep).1 g1.2 g2.2
  cases same
  exact segment_unique r1 r2 rfl


end Libp2p.PeerDown.RISCV64
