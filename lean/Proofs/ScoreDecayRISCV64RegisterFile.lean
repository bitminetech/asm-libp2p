import Proofs.DecayRISCV64Equal

noncomputable section

namespace Libp2p.ScoreDecay.RegisterFile
open Libp2p.Decay Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord)

private def csrSite := sites11[13]
private def storeSite := sites12[0]
private def statusSite := sites12[1]
private def backSite := sites12[2]

private theorem csrLinked : csrSite ∈ sites := by simp [csrSite, sites, sites11]
private theorem storeLinked : storeSite ∈ sites := by simp [storeSite, sites, sites12]
private theorem statusLinked : statusSite ∈ sites := by simp [statusSite, sites, sites12]
private theorem backLinked : backSite ∈ sites := by simp [backSite, sites, sites12]

private theorem project_counter_pointer (s : Machine) :
    projectReg s (.Regidx 10) = s.regs.get? .x10 := by
  change (s.regs.get? .x10).map (fun x : Word => x) = s.regs.get? .x10
  simp

def Total (m : Machine) := ∀ r, (projectReg m r).isSome = true

set_option maxRecDepth 4096 in
theorem tail_closed {c : Call} {p : Placement} {initial m : Machine}
    (entry : Entry c p initial) (stable : Stable p initial m)
    (rom : ImageMapped (p.view m) c.base)
    (pc : m.regs.get? .PC = some (addressAt c.base 546))
    (pointer : m.regs.get? .x10 = some c.counter)
    {s : ScalarState} (view : RegisterView m s) :
    ∃ events final, Closed c p m events final ∧ events.length = 4 ∧ events = observations c [546,550,554,556] ∧ Total final := by
  let profile := entry.profile m stable
  obtain ⟨ctl, fcsr⟩ := profile.control
  obtain ⟨status, _, mstatus, _, _⟩ := profile.data
  let flags := _get_Fcsr_FFLAGS ctl ||| (s.read (.Regidx 17)).setWidth 5
  let afterFlags := Libp2p.RISCV64.FFlags.withFflags (prepared c csrSite m) ctl status flags
  let m1 := put afterFlags .PC (nextAddress c csrSite)
  let value := s.read (.Regidx 5)
  let afterWord := patchWord (prepared c storeSite m1) (p.physical c.counter) value
  let m2 := put afterWord .PC (nextAddress c storeSite)
  let s3 := s.write (.Regidx 10) 0
  let m3 := put (replaceReg (prepared c statusSite m2) 0 (.Regidx 10)) .PC (nextAddress c statusSite)
  let m4 := put (put (prepared c backSite m3) .nextPC c.back) .PC c.back
  have stable1 : Stable p initial m1 :=
    ((stable.prepare csrSite).flags ctl status flags
      (by rw [prepared, read_put_other _ _ _ _ (by decide)]; exact fcsr)
      (by rw [prepared, read_put_other _ _ _ _ (by decide)]; exact mstatus)).put .PC _ rfl
  have view1 : RegisterView m1 s :=
    (((view.set_next_pc _).flags ctl status flags).set_pc _)
  have ptr1 : m1.regs.get? .x10 = some c.counter := by
    have current := view1 (.Regidx 10)
    have initialValue := view (.Regidx 10)
    rw [project_counter_pointer] at current initialValue
    exact current.trans (initialValue.symm.trans pointer)
  have pc1 : m1.regs.get? .PC = some (addressAt c.base storeSite.offset) := by
    rw [show m1 = put afterFlags .PC (nextAddress c csrSite) from rfl, read_put]
    simp only [nextAddress, addressAt, Libp2p.VarintLength.RISCV64.address_offset]
    rfl
  have stable2 : Stable p initial m2 :=
    (((stable1.prepare storeSite).word (p.physical c.counter) value entry.writableOrdinary).put .PC _ rfl)
  have view2 : RegisterView m2 s := ((view1.set_next_pc _).patchWord _ _).set_pc _
  have rom2 : ImageMapped (p.view m2) c.base := image_word entry rom value
  have pc2 : m2.regs.get? .PC = some (addressAt c.base statusSite.offset) := by
    rw [show m2 = put afterWord .PC (nextAddress c storeSite) from rfl, read_put]
    simp only [nextAddress, addressAt, Libp2p.VarintLength.RISCV64.address_offset]
    rfl
  have zero : ArithmeticEffect s statusSite.scalar (.Regidx 10) 0 := by
    exact .immediate (.Regidx 0) (.Regidx 10) 0 .ADDI
  have stable3 : Stable p initial m3 :=
    (((stable2.prepare statusSite).gpr (.Regidx 10) 0 rfl).put .PC _ rfl)
  have view3 : RegisterView m3 s3 := ((view2.set_next_pc _).write _ _).set_pc _
  have pc3 : m3.regs.get? .PC = some (addressAt c.base backSite.offset) := by
    rw [show m3 = put (replaceReg (prepared c statusSite m2) 0 (.Regidx 10)) .PC (nextAddress c statusSite)
      from rfl, read_put]
    simp only [nextAddress, addressAt, Libp2p.VarintLength.RISCV64.address_offset]
    rfl
  have returned : m4.regs.get? .PC = some c.back := read_put _ _ _
  have finalView : RegisterView m4 s3 := ((view3.set_next_pc _).set_next_pc _).set_pc _
  have available : Total m4 := by intro r; rw [finalView r]; rfl
  refine ⟨[observed c csrSite m, observed c storeSite m1, observed c statusSite m2, observed c backSite m3],
    m4, ?_, rfl, ?_, available⟩
  · exact .next (fflags_local entry stable csrLinked rom pc view rfl ctl status fcsr mstatus)
      (.next (store_local entry stable1 storeLinked rom pc1 view1 rfl ptr1)
        (.next (arithmetic_local entry stable2 statusLinked rom2 pc2 view2 zero)
          (.next (return_local entry stable3 backLinked rom2 pc3 view3 rfl)
            (.done _ returned))))
  · have ptr : projectReg m1 (.Regidx 10) = some c.counter := (project_counter_pointer m1).trans ptr1
    change [publicObservation c csrSite,
      { publicObservation c storeSite with data := (projectReg m1 (.Regidx 10)).map (fun a => (true, a, 8)) },
      publicObservation c statusSite, publicObservation c backSite] = _
    rw [ptr]
    rfl

theorem scalarCall_refines {c : Call} {p : Placement} {initial : Machine} {s t : ScalarState}
    (entry : Entry c p initial) (view : RegisterView initial s)
    (reader : ∀ a, s.readWord a = mappedBytes (p.view initial) a 8)
    {fuel : Nat} {path : List Nat}
    (numeric : runUntil sites 546 fuel 10
      (((s.write (.Regidx 5) (s.readWord c.counter)).write (.Regidx 6) (s.readWord c.factor)).write
        (.Regidx 12) (s.readWord c.threshold)) = some (path, t)) :
    ∃ events final, Closed c p initial events final ∧ events.length = path.length + 7 ∧
      events = observations c ([0,4,8] ++ path ++ [546,550,554,556]) ∧
      Total final := by
  obtain ⟨afterLoad, loads, prefixLoads, loadLen, loadTrace, loadMemory, loadFP, keptLoads, loadView, romLoads, pcLoads⟩ :=
    loads_prefix entry view reader
  obtain ⟨beforeWrite, middle, prefixMiddle, middleLen, middleTrace, keptPointer, midMemory, midFP, midView,
    stable, rom, pc⟩ := middlePrefix entry keptLoads romLoads (by decide) (by decide) pcLoads loadView numeric
  have pointer : beforeWrite.regs.get? .x10 = some c.counter := by
    have readFinal := midView (.Regidx 10)
    have readInitial := view (.Regidx 10)
    change (beforeWrite.regs.get? .x10).map (fun x : Word => x) = _ at readFinal
    change (initial.regs.get? .x10).map (fun x : Word => x) = _ at readInitial
    rw [entry.counterArg] at readInitial
    change some c.counter = some (s.read (.Regidx 10)) at readInitial
    have same : (((s.write (.Regidx 5) (s.readWord c.counter)).write (.Regidx 6) (s.readWord c.factor)).write
          (.Regidx 12) (s.readWord c.threshold)).read (.Regidx 10) = s.read (.Regidx 10) := rfl
    rw [keptPointer, same, ← Option.some.inj readInitial] at readFinal
    simpa using readFinal
  obtain ⟨tail, final, tailRun, tailLen, tailTrace, result⟩ := tail_closed entry stable rom pc pointer midView
  refine ⟨loads ++ middle ++ tail, final, ?_, ?_, ?_, result⟩
  · simpa only [List.append_assoc] using prefixLoads.follow (prefixMiddle.follow tailRun)
  · simp only [List.length_append, loadLen, middleLen, tailLen]
    omega
  · rw [loadTrace, middleTrace, tailTrace]
    simp only [observations, List.filterMap_append]

private theorem serial {c : Call} {p : Placement} {s t : Machine} {trace : List Observation}
    (closed : Closed c p s trace t) : Serial c s trace t := by
  induction closed with
  | done state ret => exact .done state ret
  | next step rest ih => exact .next (step [] (by simp)) ih

theorem call_numeric_refines {c : Call} {p : Placement} {initial : Machine} {s : ScalarState}
    (entry : Entry c p initial) (view : RegisterView initial s)
    (reader : ∀ a, s.readWord a = mappedBytes (p.view initial) a 8) :
    ∃ final, Run c p initial final ∧ Total final := by
  let actual := ((s.write (.Regidx 5) (s.readWord c.counter)).write (.Regidx 6) (s.readWord c.factor)).write
    (.Regidx 12) (s.readWord c.threshold)
  have a : actual.read (.Regidx 5) = s.readWord c.counter := rfl
  have b : actual.read (.Regidx 6) = s.readWord c.factor := rfl
  have t : actual.read (.Regidx 12) = s.readWord c.threshold := rfl
  obtain ⟨_, path, scratch, run, value, flags⟩ := numeric_from_loaded_words actual
  obtain ⟨events, final, closed, length, trace, total⟩ := scalarCall_refines entry view reader run
  have bounded := middle_budget run
  have exactBudget := runUntil_budget run (budget := 123) bounded
  have publicRun := public_path (t := loaded c p initial)
    (a.trans (reader c.counter)) (b.trans (reader c.factor)) (t.trans (reader c.threshold)) exactBudget
  obtain ⟨publicFinal, publicRun⟩ := publicRun
  have eq : events = callTrace c p initial := by rw [trace, callTrace, publicRun]; rfl
  rw [eq] at closed
  exact ⟨final,serial closed,total⟩

theorem run_entry {c : Call} {p : Placement} {initial : Machine} (entry : Entry c p initial) :
    ∃ final, Run c p initial final ∧ Total final := by
  let scalar : ScalarState :=
    { regs := fun r => (projectReg initial r).getD 0
      readWord := fun a => mappedBytes (p.view initial) a 8 }
  have view : RegisterView initial scalar := by
    intro r
    have has := entry.registerFile r
    cases eq : projectReg initial r with
    | none => simp [eq] at has
    | some value =>
      change some value = some (if r == LeanRV64D.Functions.zreg then 0 else (projectReg initial r).getD 0)
      split
      · rename_i zero
        cases r with
        | Regidx i =>
          change (i == 0#5) = true at zero
          rw [beq_iff_eq.mp zero] at eq
          exact eq.symm
      · rw [eq]
        rfl
  exact call_numeric_refines entry view (fun _ => rfl)

end Libp2p.ScoreDecay.RegisterFile
