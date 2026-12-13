import Proofs.DecayRISCV64Invariants

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites)

inductive Prefix (c : Call) (p : Placement) : Machine → List Observation → Machine → Prop
  | done (s : Machine) : Prefix c p s [] s
  | next {s t final : Machine} {event : Observation} {events : List Observation}
      (step : ∀ writes, (∀ w ∈ writes, PeerSafe c p w.1) →
        ObservedStep c event (applyPeerWrites s writes) (applyPeerWrites t writes))
      (rest : Prefix c p t events final) : Prefix c p s (event :: events) final

theorem Prefix.follow {c : Call} {p : Placement} {s t final : Machine} {before after : List Observation}
    (prefixRun : Prefix c p s before t) (rest : Closed c p t after final) :
    Closed c p s (before ++ after) final := by
  induction prefixRun with
  | done => exact rest
  | next step _ ih => exact .next step (ih rest)

private def loadSite0 := sites0[0]
private def loadSite1 := sites0[1]
private def loadSite2 := sites0[2]

private theorem loadLinked0 : loadSite0 ∈ sites := by simp [loadSite0, sites, sites0]
private theorem loadLinked1 : loadSite1 ∈ sites := by simp [loadSite1, sites, sites0]
private theorem loadLinked2 : loadSite2 ∈ sites := by simp [loadSite2, sites, sites0]

private theorem replace_memory (s : Machine) (r : regidx) (word : Word) :
    (replaceReg s word r).mem = s.mem := by
  cases r with
  | Regidx index =>
    simp only [replaceReg]
    split <;> rfl

private theorem load_memory (c : Call) (site : Site) (m : Machine) (dst : regidx) (word : Word) :
    (put (replaceReg (prepared c site m) word dst) .PC (nextAddress c site)).mem = m.mem :=
  replace_memory (prepared c site m) dst word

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
    let x := s.readWord c.counter
    let y := s.readWord c.factor
    let z := s.readWord c.threshold
    let t := ((s.write (.Regidx 5) x).write (.Regidx 6) y).write (.Regidx 12) z
    ∃ next events, Prefix c p m events next ∧ events.length = 3 ∧ next.mem = m.mem ∧
      Stable p m next ∧ RegisterView next t ∧ ImageMapped (p.view next) c.base ∧
      next.regs.get? .PC = some (addressAt c.base 10) := by
  dsimp only
  let x := s.readWord c.counter
  let y := s.readWord c.factor
  let z := s.readWord c.threshold
  let s1 := s.write (.Regidx 5) x
  let s2 := s1.write (.Regidx 6) y
  let m1 := put (replaceReg (prepared c loadSite0 m) x (.Regidx 5)) .PC (nextAddress c loadSite0)
  let m2 := put (replaceReg (prepared c loadSite1 m1) y (.Regidx 6)) .PC (nextAddress c loadSite1)
  let m3 := put (replaceReg (prepared c loadSite2 m2) z (.Regidx 12)) .PC (nextAddress c loadSite2)
  have r10 : s.read (.Regidx 10) = c.counter := by
    have projected := view (.Regidx 10)
    change (m.regs.get? .x10).map (fun x : Word => x) = _ at projected
    rw [entry.counterArg] at projected
    exact (Option.some.inj projected).symm
  have r11 : s.read (.Regidx 11) = c.factor := by
    have projected := view (.Regidx 11)
    change (m.regs.get? .x11).map (fun x : Word => x) = _ at projected
    rw [entry.factorArg] at projected
    exact (Option.some.inj projected).symm
  have r12 : s.read (.Regidx 12) = c.threshold := by
    have projected := view (.Regidx 12)
    change (m.regs.get? .x12).map (fun x : Word => x) = _ at projected
    rw [entry.thresholdArg] at projected
    exact (Option.some.inj projected).symm
  have r11' : s1.read (.Regidx 11) = c.factor := by
    rw [show s1 = s.write (.Regidx 5) x from rfl, read_after]
    exact r11
  have r12' : s2.read (.Regidx 12) = c.threshold := by
    rw [show s2 = (s.write (.Regidx 5) x).write (.Regidx 6) y from rfl, read_after]
    change (s.write (.Regidx 5) x).read (.Regidx 12) = _
    rw [read_after]
    exact r12
  have pc0 : m.regs.get? .PC = some (addressAt c.base loadSite0.offset) := by
    simpa [loadSite0, sites0, addressAt] using entry.pc
  have pc1 : m1.regs.get? .PC = some (addressAt c.base loadSite1.offset) :=
    (read_put _ _ _).trans (congrArg some (Libp2p.VarintLength.RISCV64.address_offset _ _ _))
  have pc2 : m2.regs.get? .PC = some (addressAt c.base loadSite2.offset) :=
    (read_put _ _ _).trans (congrArg some (Libp2p.VarintLength.RISCV64.address_offset _ _ _))
  have pc3 : m3.regs.get? .PC = some (addressAt c.base 10) :=
    (read_put _ _ _).trans (congrArg some (Libp2p.VarintLength.RISCV64.address_offset _ _ _))
  have stable := Stable.refl p m
  obtain ⟨stable1, view1, rom1, mem1⟩ :=
    arithmeticFrame (site := loadSite0) view stable entry.codeMapped (.Regidx 5) x rfl
  obtain ⟨stable2, view2, rom2, mem2⟩ :=
    arithmeticFrame (site := loadSite1) view1 stable1 rom1 (.Regidx 6) y rfl
  obtain ⟨stable3, view3, rom3, _⟩ :=
    arithmeticFrame (site := loadSite2) view2 stable2 rom2 (.Regidx 12) z rfl
  refine ⟨m3, [observed c loadSite0 m, observed c loadSite1 m1, observed c loadSite2 m2],
    ?_, rfl, ?_, stable3, view3, rom3, pc3⟩
  refine Prefix.next (t := m1) ?_ (Prefix.next (t := m2) ?_ (Prefix.next (t := m3) ?_ (.done _)))
  · simpa only [r10] using load_local entry stable loadLinked0 entry.codeMapped pc0 view
      (.Regidx 10) (.Regidx 5) rfl (by rw [r10]; simp [Call.buffers]) (by rw [reader])
  · simpa only [r11'] using load_local (s := s1) entry stable1 loadLinked1 rom1 pc1 view1
      (.Regidx 11) (.Regidx 6) rfl (by rw [r11']; simp [Call.buffers]) (by
        change mappedBytes (p.view m1) (s1.read (.Regidx 11)) 8 = s.readWord (s1.read (.Regidx 11))
        rw [reader, mem1])
  · simpa only [r12'] using load_local (s := s2) entry stable2 loadLinked2 rom2 pc2 view2
      (.Regidx 12) (.Regidx 12) rfl (by rw [r12']; simp [Call.buffers]) (by
        change mappedBytes (p.view m2) (s2.read (.Regidx 12)) 8 = s.readWord (s2.read (.Regidx 12))
        rw [reader, mem2, mem1])

  · exact (load_memory c loadSite2 m2 _ z).trans
      ((load_memory c loadSite1 m1 _ y).trans (load_memory c loadSite0 m _ x))

end Libp2p.Decay.RISCV64
