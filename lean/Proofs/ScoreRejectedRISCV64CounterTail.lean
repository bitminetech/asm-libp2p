import Proofs.BehaviourPenaltyRISCV64Invariants

noncomputable section

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord)

private def csrSite := scalarSites[106]'(by decide +kernel)
private def storeSite := scalarSites[107]'(by decide +kernel)
private def statusSite := scalarSites[108]'(by decide +kernel)
private def backSite := scalarSites[109]'(by decide +kernel)

private theorem csrLinked : csrSite ∈ scalarSites := List.getElem_mem (by decide +kernel)
private theorem storeLinked : storeSite ∈ scalarSites := List.getElem_mem (by decide +kernel)
private theorem statusLinked : statusSite ∈ scalarSites := List.getElem_mem (by decide +kernel)
private theorem backLinked : backSite ∈ scalarSites := List.getElem_mem (by decide +kernel)

private theorem project_counter_pointer (s : Machine) :
    projectReg s (.Regidx 10) = s.regs.get? .x10 := by
  change (s.regs.get? .x10).map (fun x : Word => x) = s.regs.get? .x10
  simp

set_option maxRecDepth 4096 in
theorem tail_registers {c : Call} {p : Placement} {initial m : Machine}
    (entry : Entry c p initial) (stable : Stable p initial m)
    (rom : ImageMapped (p.view m) c.base)
    (pc : m.regs.get? .PC = some (addressAt c.base 332))
    (pointer : m.regs.get? .x10 = some c.counter)
    {s : ScalarState} (view : RegisterView m s) :
    ∃ events final, Closed c p m events final ∧ events.map TraceEvent.pc = [332, 336, 338, 340].map (addressAt c.base) ∧
      TailResult c p m final (s.read (.Regidx 13)) ((s.read (.Regidx 12)).setWidth 5) ∧
      Stable p initial final ∧ (∃ v, RegisterView final v) ∧ byteTraffic events = [(true, c.counter, 8)] ∧
      events = expectedTrace c [332,336,338,340] := by
  let profile := entry.profile m stable
  obtain ⟨ctl, fcsr⟩ := profile.control
  obtain ⟨status, _, mstatus, _, _⟩ := profile.data
  let flags := _get_Fcsr_FFLAGS ctl ||| (s.read (.Regidx 12)).setWidth 5
  let afterFlags := Libp2p.RISCV64.FFlags.withFflags (prepared c csrSite m) ctl status flags
  let m1 := put afterFlags .PC (nextAddress c csrSite)
  let value := s.read (.Regidx 13)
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
  have statusZero : m4.regs.get? .x10 = some 0 := by
    have projected := finalView (.Regidx 10)
    rw [project_counter_pointer] at projected
    exact projected
  refine ⟨[observed c csrSite m, observed c storeSite m1, observed c statusSite m2, observed c backSite m3],
    m4, ?_, rfl, ⟨rfl, returned, statusZero, ctl, status, fcsr, mstatus, ?_, ?_⟩,
    (((stable3.prepare backSite).put .nextPC _ rfl).put .PC _ rfl), ⟨s3,finalView⟩, ?_, ?_⟩
  · exact .next (fflags_local entry stable csrLinked rom pc view rfl ctl status fcsr mstatus)
      (.next (store_local entry stable1 storeLinked rom pc1 view1 rfl ptr1)
        (.next (arithmetic_local entry stable2 statusLinked rom2 pc2 view2 zero)
          (.next (return_local entry stable3 backLinked rom2 pc3 view3 rfl)
            (.done _ returned))))
  · have noPC : Register.fcsr ≠ .PC := by decide
    have noNext : Register.fcsr ≠ .nextPC := by decide
    simp only [m4, m3, m2, m1, afterWord, prepared, read_put_other _ _ _ _ noPC,
      read_put_other _ _ _ _ noNext, read_replace_non_gpr _ _ _ .fcsr rfl, patchWord_registers]
    exact (fflags_registers (prepared c csrSite m) ctl status flags).1
  · have noPC : Register.mstatus ≠ .PC := by decide
    have noNext : Register.mstatus ≠ .nextPC := by decide
    simp only [m4, m3, m2, m1, afterWord, prepared, read_put_other _ _ _ _ noPC,
      read_put_other _ _ _ _ noNext, read_replace_non_gpr _ _ _ .mstatus rfl, patchWord_registers]
    exact (fflags_registers (prepared c csrSite m) ctl status flags).2
  · have pointer := project_counter_pointer m1 |>.trans ptr1
    change ((projectReg m1 (.Regidx 10)).map (fun a => (true, a, 8))).toList = _
    rw [pointer]
    rfl
  · have pointer := project_counter_pointer m1 |>.trans ptr1
    have data : observed c storeSite m1 = expectedAt c storeSite := by
      change (⟨addressAt c.base 336, _, (projectReg m1 (.Regidx 10)).map fun a => (true, a, 8)⟩ : TraceEvent) = _
      rw [pointer]
      rfl
    rw [data]
    rfl

end Libp2p.BehaviourPenalty.RISCV64
