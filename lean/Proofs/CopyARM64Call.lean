import Proofs.CopyARM64Plan

namespace Libp2p.Copy.ARM64

open Arm64

private theorem passesPerm (wide : Bool) (n : Nat) (m : Arm64.Memory) (src dst : Word) :
    ∀ a, (passesMemory wide n m src dst).perm a = m.perm a := by
  induction n generalizing m src dst with
  | zero => intro a; rfl
  | succ n ih =>
    intro a
    simp only [passesMemory, ih]
    cases wide <;> simp only [passMemory, Bool.false_eq_true, if_true, if_false,
      Arm64.Memory.write64, Libp2p.VarintLength.ARM64.write8_perm]

theorem mixedPerm (m : Arm64.Memory) (src dst : Word) (count : Nat) :
    ∀ a, (mixedMemory m src dst count).perm a = m.perm a := by
  intro a
  simp only [mixedMemory, passesPerm]

theorem resultKind (job : WordJob) (source destination : Word) :
    let plan := wordPlan job source destination
    (plan.1 = 1 ∨ plan.1 = 2) ∧ plan.2 = none ∨
      ∃ src dst count, plan = (0, some (src, dst, count)) := by
  unfold wordPlan
  repeat' split
  all_goals
    first
    | exact Or.inl ⟨Or.inl rfl, rfl⟩
    | exact Or.inl ⟨Or.inr rfl, rfl⟩
    | exact Or.inr ⟨_, _, _, rfl⟩

theorem staysLR {base : Word} {s t : State} {trail : List Event}
    (run : Observed base trail s t) : t.readReg64 .lr = s.readReg64 .lr :=
  run.preserves.2 (30#5) (by decide)

set_option maxHeartbeats 1600000 in
theorem invoke {base : Word} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = sitePC base 0) (readable : readableDescriptor s)
    (stopOutside : ∀ i : Site, s.readReg64 .lr ≠ sitePC base i)
    (rights : ∀ src dst count, (wordPlan (readJob s) (s.readReg64 .x1) (s.readReg64 .x2)).2 =
      some (src, dst, count) → PayloadRights base s.mem src dst count) :
    let plan := wordPlan (readJob s) (s.readReg64 .x1) (s.readReg64 .x2)
    ∃ t, Observed base
      (validationEvents base (s.readReg64 .x0) (readJob s) ++ outcomeEvents base plan) s t ∧
      StepsUntil (program base) (fun u => u.pc = s.readReg64 .lr) s t ∧
      t.pc = s.readReg64 .lr ∧ t.readReg64 .x0 = BitVec.ofNat 64 plan.1 ∧
      Preserves s t ∧ t.status = .Running ∧ Shadow t.mem (outcomeBytes s.mem plan.2) ∧
      (plan.2 = none → t.mem = s.mem) ∧ (∀ a, t.mem.perm a = s.mem.perm a) := by
  let plan := wordPlan (readJob s) (s.readReg64 .x1) (s.readReg64 .x2)
  obtain ⟨a, validated, apc, amem, liveA, addresses⟩ := validationPlan image live entry readable
  have aLive : a.status = .Running := liveA.trans live
  have aImage : ImageLoaded base a.mem := amem ▸ image
  have observedCases := resultKind (readJob s) (s.readReg64 .x1) (s.readReg64 .x2)
  change ((plan.1 = 1 ∨ plan.1 = 2) ∧ plan.2 = none) ∨
    (∃ src dst count, plan = (0, some (src, dst, count))) at observedCases
  change a.pc = sitePC base (planStatusSite plan) at apc
  rcases observedCases with ⟨fail, noPlan⟩ | ⟨src, dst, count, ok⟩
  · let exit := exitFor plan.1
    have known : exit = success ∨ exit = tooSmall ∨ exit = invalid := by
      rcases fail with one | two
      · exact Or.inr (Or.inl (by simp [exit, exitFor, one]))
      · exact Or.inr (Or.inr (by simp [exit, exitFor, two]))
    have exitSite : planStatusSite plan = exit.statusSite := by
      rcases fail with eq | eq <;> simp [planStatusSite, exit, exitFor, eq, tooSmall, invalid]
    have exitCode : exit.code = BitVec.ofNat 64 plan.1 := by
      rcases fail with eq | eq <;> simp [exit, exitFor, eq, tooSmall, invalid] <;> rfl
    obtain ⟨t, done, tpc, code, tmem, tlive⟩ :=
      finish exit known aImage aLive (by rw [apc, exitSite])
    have run : Observed base
        (validationEvents base (s.readReg64 .x0) (readJob s) ++ outcomeEvents base plan) s t := by
      simpa only [outcomeEvents, noPlan, List.nil_append, exitEvents] using validated.trans done
    have mem := tmem.trans amem
    refine ⟨t, run, observed_first_return run stopOutside, tpc.trans (staysLR validated),
      code.trans exitCode, run.preserves, tlive.trans aLive, ?_, fun _ => mem, by intro a; rw [mem]⟩
    rw [mem, show plan.2 = none from noPlan]
    exact fun _ _ => rfl
  · have payload : plan.2 = some (src, dst, count) := congrArg Prod.snd ok
    obtain ⟨rSource, rDest, rCount⟩ := addresses src dst count payload
    have grant := rights src dst count payload
    have ready : a.pc = sitePC base 29 := by rw [apc, ok]; rfl
    obtain ⟨b, copied, bpc, blive, bimage, bmem⟩ := runPayload aImage aLive ready
      (by rw [rSource, rDest, rCount, amem]; exact grant.words)
      (by rw [rSource, rDest, rCount, amem]; exact grant.bytes)
    rw [rSource, rDest, rCount] at copied
    rw [rSource, rDest, rCount, amem] at bmem
    obtain ⟨t, done, tpc, code, tmem, tlive⟩ := finish success (Or.inl rfl) bimage blive bpc
    have toFinish := validated.trans copied
    have run : Observed base
        (validationEvents base (s.readReg64 .x0) (readJob s) ++ outcomeEvents base plan) s t := by
      simpa only [outcomeEvents, ok, exitEvents, exitFor, List.append_assoc] using toFinish.trans done
    have exactMem : Shadow t.mem (outcomeBytes s.mem plan.2) := by
      rw [tmem, bmem, payload]
      simpa only [outcomeBytes, BitVec.ofNat_toNat] using
        mixedMemory_exact s.mem src.toNat dst.toNat count.toNat grant.sourceFit grant.destinationFit grant.overlap
    refine ⟨t, run, observed_first_return run stopOutside, tpc.trans (staysLR toFinish),
      ?_, run.preserves, tlive.trans blive, exactMem, ?_, ?_⟩
    · change t.readReg64 .x0 = BitVec.ofNat 64 plan.1
      rw [ok]
      exact code
    · intro impossible
      rw [payload] at impossible
      cases impossible
    · rw [tmem, bmem]
      exact mixedPerm _ _ _ _

end Libp2p.Copy.ARM64
