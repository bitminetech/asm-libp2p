import Proofs.FanoutClearTopicRISCV64Fetch
import Proofs.PeerTopicAtRISCV64Equal
import Requirements.FanoutClearTopicRISCV64

namespace Libp2p.FanoutClearTopic.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation Site granulesAt)
open VarintLength.RISCV64 (patchWord)
open PeerTopicAt.RISCV64 (FirstReturn)

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

theorem execute_scalar_of_site {site : Site} (member : site ∈ sites) :
    execute site.instr = QEvent.RISCV64.executeScalar site.scalar := by
  have expansion := scalar_at member
  cases kind : site.encoding with
  | base bits =>
    simp only [kind] at expansion
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | compressed bits =>
    simp only [kind] at expansion
    rw [execute, expansion]

private theorem run_read (m : Machine) (r : Register) (v : RegisterType r)
    (h : m.regs.get? r = some v) :
    (LeanRV64D.readReg r).run m = .ok v m := by
  unfold LeanRV64D.readReg PreSail.readReg
  rw [run_bind]
  have hg : (get : SailM Machine).run m = .ok m m := rfl
  rw [hg]
  simp only
  rw [h]
  rfl

private theorem read_put (m : Machine) (r : Register) (v : RegisterType r) :
    (put m r v).regs.get? r = some v := Discv5.RISCV64.LinuxRAM.read_put m r v

private theorem run_tick (s : Machine) (pc : BitVec 64) (known : s.regs.get? .nextPC = some pc) :
    (tick_pc ()).run s = .ok () (put s .PC pc) := by
  simp only [tick_pc, run_bind, run_read _ .nextPC _ known]
  have write : (LeanRV64D.writeReg .PC pc).run s = .ok () (put s .PC pc) := rfl
  rw [write]
  simp only
  rw [run_read _ .PC _ (read_put s .PC pc)]
  rfl

/-- A decoded site retires with its actual instruction width. -/
theorem retire_site {s updated : Machine} {site : Site} (member : site ∈ sites)
    (current target : BitVec 64) (atPC : s.regs.get? .PC = some current)
    (effect : (QEvent.RISCV64.executeScalar site.scalar).run
      (put s .nextPC (current + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) updated)
    (atNext : updated.regs.get? .nextPC = some target) :
    (retireDecoded site.encoding.width site.instr).run s = .ok true (put updated .PC target) := by
  have readPC : (get_arch_pc ()).run s = .ok current s := run_read s .PC current atPC
  have next (pc : BitVec 64) : (set_next_pc pc).run s = .ok () (put s .nextPC pc) := rfl
  simp only [retireDecoded, run_bind, readPC, next, execute_scalar_of_site member,
    effect, run_tick _ _ atNext, run_pure]

theorem liftLeaf {base : Address} {s t : Machine} {trace : List PeerTopicAt.RISCV64.Observation}
    (run : FirstReturn (leaf base) (resume base) s trace t) :
    Retires base (trace.map (observedLeaf (leaf base))) s t := by
  induction run with
  | done => exact .done _
  | next site beforeReturn inImage atPC fetched decoded retired _ ih =>
    exact .next (.peerTopic ⟨⟨site, inImage, beforeReturn, atPC, fetched, decoded, retired, rfl⟩⟩) ih

theorem leafReturns {base stop : Address} {s t : Machine} {trace : List PeerTopicAt.RISCV64.Observation}
    (run : FirstReturn base stop s trace t) : t.regs.get? .PC = some stop := by
  induction run with
  | done _ returned => exact returned
  | next _ _ _ _ _ _ _ _ ih => exact ih

theorem callLeaf {base : Address} {c : PeerTopicAt.RISCV64.Call} {p : Placement} {s : Machine}
    (entry : PeerTopicAt.RISCV64.Entry c p s)
    (target : c.base = leaf base) (link : c.stop = resume base) :
    ∃ t, Retires base ((PeerTopicAt.RISCV64.trace c).map (observedLeaf (leaf base))) s t ∧
      PeerTopicAt.RISCV64.Stable p s t ∧ t.regs.get? .x10 = some 0#64 ∧
      t.mem = PeerTopicAt.RISCV64.referenceMemory c p s ∧ t.regs.get? .PC = some c.stop := by
  obtain ⟨t, run, stable, status, memory⟩ :=
    PeerTopicAt.RISCV64.closed_refinement entry.boundary entry.loaded entry.pc entry.stateArg
      entry.indexArg entry.outputArg entry.link
  have serial := run.serial
  have returned := leafReturns serial
  rw [target, link] at serial
  exact ⟨t, liftLeaf serial, stable, status, memory, returned⟩

end Libp2p.FanoutClearTopic.RISCV64
