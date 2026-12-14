import Proofs.BehaviourPenaltyRISCV64Invariants

noncomputable section

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites)

inductive Prefix (c : Call) (p : Placement) : Machine → List TraceEvent → Machine → Prop
  | done (s : Machine) : Prefix c p s [] s
  | next {s t final : Machine} {event : TraceEvent} {events : List TraceEvent}
      (step : ∀ writes, (∀ w ∈ writes, PeerSafe c p w.1) →
        ObservedStep c event (applyPeerWrites s writes) (applyPeerWrites t writes))
      (rest : Prefix c p t events final) : Prefix c p s (event :: events) final

theorem Prefix.follow {c : Call} {p : Placement} {s t final : Machine} {before after : List TraceEvent}
    (prefixRun : Prefix c p s before t) (rest : Closed c p t after final) :
    Closed c p s (before ++ after) final := by
  induction prefixRun with
  | done => exact rest
  | next step _ ih => exact .next step (ih rest)

private def loadSite0 := scalarSites[0]'(by decide +kernel)
private def loadSite1 := scalarSites[1]'(by decide +kernel)

private theorem loadLinked0 : loadSite0 ∈ scalarSites := List.getElem_mem (by decide +kernel)
private theorem loadLinked1 : loadSite1 ∈ scalarSites := List.getElem_mem (by decide +kernel)

private theorem replace_memory (s : Machine) (r : regidx) (word : Word) :
    (replaceReg s word r).mem = s.mem := by
  cases r with
  | Regidx index =>
    simp only [replaceReg]
    split <;> rfl

private theorem load_memory (c : Call) (site : Site) (m : Machine) (dst : regidx) (word : Word) :
    (put (replaceReg (prepared c site m) word dst) .PC (nextAddress c site)).mem = m.mem :=
  replace_memory (prepared c site m) dst word

theorem KeepsControl.trans {s t u : Machine} (a : KeepsControl s t) (b : KeepsControl t u) :
    KeepsControl s u := ⟨b.1.trans a.1, b.2.trans a.2⟩

theorem KeepsControl.putPC (s : Machine) (pc : Address) :
    KeepsControl s (put s .PC pc) :=
  ⟨read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide)⟩

theorem KeepsControl.putNext (s : Machine) (pc : Address) :
    KeepsControl s (put s .nextPC pc) :=
  ⟨read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide)⟩

theorem KeepsControl.prepare (c : Call) (site : Site) (s : Machine) :
    KeepsControl s (prepared c site s) := KeepsControl.putNext _ _

theorem KeepsControl.arithmetic (c : Call) (site : Site) (s : Machine) (dst : regidx) (word : Word) :
    KeepsControl s (put (replaceReg (prepared c site s) word dst) .PC (nextAddress c site)) :=
  ((KeepsControl.prepare c site s).trans
    ⟨read_replace_non_gpr _ _ _ .fcsr rfl, read_replace_non_gpr _ _ _ .mstatus rfl⟩).trans
      (KeepsControl.putPC _ _)

theorem arithmeticFrame {c : Call} {p : Placement} {initial m : Machine} {site : Site}
    {s : ScalarState} (view : RegisterView m s) (stable : Stable p initial m)
    (rom : ImageMapped (p.view m) c.base) (dst : regidx) (word : Word)
    (allowed : writableGpr dst = true) :
    let next := put (replaceReg (prepared c site m) word dst) .PC (nextAddress c site)
    Stable p initial next ∧ RegisterView next (s.write dst word) ∧
      ImageMapped (p.view next) c.base ∧
      (∀ a, mappedBytes (p.view next) a 8 = mappedBytes (p.view m) a 8) := by
  refine ⟨((stable.prepare site).gpr dst word allowed).put .PC _ rfl,
    ((view.set_next_pc _).write _ _).set_pc _, ?_, ?_⟩
  all_goals
    have same : p.view (put (replaceReg (prepared c site m) word dst) .PC (nextAddress c site)) =
        p.view m := by
      unfold Placement.view
      rw [load_memory]
    rw [same]
  · exact rom
  · exact fun _ => rfl


private theorem read_after (s : ScalarState) (i j : BitVec 5) (value : Word) :
    (s.write (.Regidx i) value).read (.Regidx j) =
      if j = 0#5 then 0 else if i = j then value else s.read (.Regidx j) := by
  have isZero : ((regidx.Regidx j) == zreg) = (j == 0#5) := rfl
  have same : ((regidx.Regidx i) == (regidx.Regidx j)) = (i == j) := rfl
  simp only [ScalarState.read, ScalarState.write, isZero, same, beq_iff_eq]
  by_cases z : j = 0#5 <;> simp [z]

set_option maxRecDepth 4096 in
theorem loads_prefix {c : Call} {p : Placement} {m : Machine} {s : ScalarState}
    (entry : Entry c p m) (view : RegisterView m s)
    (reader : ∀ a, s.readWord a = mappedBytes (p.view m) a 8) :
    let t := (s.write (.Regidx 11) (s.readWord c.count)).write (.Regidx 13) (s.readWord c.counter)
    ∃ next events, Prefix c p m events next ∧
      events.map TraceEvent.pc = [c.base, addressAt c.base 2] ∧ next.mem = m.mem ∧
      Stable p m next ∧ RegisterView next t ∧ ImageMapped (p.view next) c.base ∧
      next.regs.get? .PC = some (addressAt c.base 4) ∧ KeepsControl m next ∧
      byteTraffic events = [(false, c.count, 8), (false, c.counter, 8)] ∧
      events = expectedTrace c [0,2] := by
  dsimp only
  let count := s.readWord c.count
  let old := s.readWord c.counter
  let s1 := s.write (.Regidx 11) count
  let m1 := put (replaceReg (prepared c loadSite0 m) count (.Regidx 11)) .PC (nextAddress c loadSite0)
  let m2 := put (replaceReg (prepared c loadSite1 m1) old (.Regidx 13)) .PC (nextAddress c loadSite1)
  have r10 : s.read (.Regidx 10) = c.counter := by
    have projected := view (.Regidx 10)
    change (m.regs.get? .x10).map (fun x : Word => x) = _ at projected
    rw [entry.counterArg] at projected
    exact (Option.some.inj projected).symm
  have r11 : s.read (.Regidx 11) = c.count := by
    have projected := view (.Regidx 11)
    change (m.regs.get? .x11).map (fun x : Word => x) = _ at projected
    rw [entry.countArg] at projected
    exact (Option.some.inj projected).symm
  have r10' : s1.read (.Regidx 10) = c.counter := by
    rw [show s1 = s.write (.Regidx 11) count from rfl, read_after]
    exact r10
  have pc0 : m.regs.get? .PC = some (addressAt c.base loadSite0.offset) := by
    change m.regs.get? .PC = some (c.base + 0#64)
    rw [BitVec.add_zero]
    exact entry.pc
  have pc1 : m1.regs.get? .PC = some (addressAt c.base loadSite1.offset) :=
    (read_put _ _ _).trans (congrArg some (Libp2p.VarintLength.RISCV64.address_offset _ _ _))
  have pc2 : m2.regs.get? .PC = some (addressAt c.base 4) :=
    (read_put _ _ _).trans (congrArg some (Libp2p.VarintLength.RISCV64.address_offset _ _ _))
  have stable := Stable.refl p m
  obtain ⟨stable1, view1, rom1, mem1⟩ :=
    arithmeticFrame (site := loadSite0) view stable entry.codeMapped (.Regidx 11) count rfl
  obtain ⟨stable2, view2, rom2, _⟩ :=
    arithmeticFrame (site := loadSite1) view1 stable1 rom1 (.Regidx 13) old rfl
  refine ⟨m2, [observed c loadSite0 m, observed c loadSite1 m1], ?_, ?_,
    (load_memory c loadSite1 m1 _ old).trans (load_memory c loadSite0 m _ count),
    stable2, view2, rom2, pc2, (KeepsControl.arithmetic c loadSite0 m _ _).trans
      (KeepsControl.arithmetic c loadSite1 m1 _ _), ?_, ?_⟩
  · refine Prefix.next (t := m1) ?_ (Prefix.next (t := m2) ?_ (.done _))
    · simpa only [r11] using load_local entry stable loadLinked0 entry.codeMapped pc0 view
        (.Regidx 11) (.Regidx 11) rfl (by rw [r11]; simp [Call.buffers]) (by rw [reader])
    · simpa only [r10'] using load_local (s := s1) entry stable1 loadLinked1 rom1 pc1 view1
        (.Regidx 10) (.Regidx 13) rfl (by rw [r10']; simp [Call.buffers]) (by
          change mappedBytes (p.view m1) (s1.read (.Regidx 10)) 8 = s.readWord (s1.read (.Regidx 10))
          rw [reader, mem1])
  · change [c.base + 0#64, addressAt c.base 2] = _
    rw [BitVec.add_zero]
  · have a := view (.Regidx 11)
    have b := view1 (.Regidx 10)
    rw [r11] at a
    rw [r10'] at b
    change ([projectReg m (.Regidx 11), projectReg m1 (.Regidx 10)].filterMap
      (fun a => a.map (fun x => (false, x, 8)))) = _
    rw [a,b]
    rfl
  · have a := view (.Regidx 11)
    have b := view1 (.Regidx 10)
    rw [r11] at a
    rw [r10'] at b
    have first : observed c loadSite0 m = expectedAt c loadSite0 := by
      change (⟨addressAt c.base 0, _, (projectReg m (.Regidx 11)).map fun x => (false, x, 8)⟩ : TraceEvent) = _
      rw [a]
      rfl
    have second : observed c loadSite1 m1 = expectedAt c loadSite1 := by
      change (⟨addressAt c.base 2, _, (projectReg m1 (.Regidx 10)).map fun x => (false, x, 8)⟩ : TraceEvent) = _
      rw [b]
      rfl
    rw [first, second]
    rfl

end Libp2p.BehaviourPenalty.RISCV64
