import Proofs.DecayRISCV64Call
import Proofs.VarintLengthRISCV64Output

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64
  (patchWord patchWord_mem_congr patchWord_byte applyPeerWrites applyPeerWrites_regs view_patch_peer)

private theorem Closed.serial {c : Call} {p : Placement} {s t : Machine} {trace : List Observation}
    (closed : Closed c p s trace t) : Serial c s trace t := by
  induction closed with
  | done state ret => exact .done state ret
  | next step rest ih => exact .next (step [] (by simp)) ih

private theorem fetchWidth {left right : YamuxHeader.RISCV64.Encoding}
    (same : fetchedEncoding left = fetchedEncoding right) : left.width = right.width := by
  cases left <;> cases right <;> cases same <;> rfl

private theorem single_deterministic {c : Call} {first second : Site} {s a b : Machine}
    (ha : Single c first s a) (hb : Single c second s b) : a = b := by
  have fetch := ha.fetched.symm.trans hb.fetched
  have widths := fetchWidth (EStateM.Result.ok.inj fetch).1
  have enc : first.encoding = second.encoding := by
    have same := (EStateM.Result.ok.inj fetch).1
    cases h1 : first.encoding <;> cases h2 : second.encoding <;> rw [h1, h2] at same <;>
      cases same <;> rfl
  have decode := ha.decoded
  rw [enc, hb.decoded] at decode
  have instructions := (EStateM.Result.ok.inj decode).1
  have retire := ha.retired
  rw [widths, ← instructions, hb.retired] at retire
  exact (EStateM.Result.ok.inj retire).2.symm

private theorem Serial.unique {c : Call} {s a b : Machine} {trace : List Observation}
    (ha : Serial c s trace a) (hb : Serial c s trace b) : a = b := by
  induction ha generalizing b with
  | done => cases hb; rfl
  | next ha _ ih =>
    cases hb with
    | next hb suffix =>
      obtain ⟨_, _, aa, _⟩ := ha.linked
      obtain ⟨_, _, bb, _⟩ := hb.linked
      cases single_deterministic aa bb
      exact ih suffix

private theorem Serial.beforeReturn {c : Call} {s final : Machine} {trace : List Observation}
    (run : Serial c s trace final) : ∀ event ∈ trace, event.pc ≠ c.back := by
  induction run with
  | done => simp
  | next step _ ih =>
    intro event member
    rcases List.mem_cons.mp member with rfl | tail
    · obtain ⟨_, _, single, rfl⟩ := step.linked
      intro h
      exact single.inside (single.pc.trans (congrArg some h))
    · exact ih event tail

private theorem dataAllowed {c : Call} {path : List Nat} {event : Observation}
    (member : event ∈ observations c path) : DataAllowed c event := by
  obtain ⟨offset, _, found⟩ := List.mem_filterMap.mp member
  cases site : sites.find? (fun atSite => atSite.offset == offset) with
  | none => simp [site] at found
  | some linked =>
    have eq : publicObservation c linked = event := Option.some.inj (by simpa only [site, Option.map_some] using found)
    subst event
    intro write address size data
    change publicData c linked.offset = some (write, address, size) at data
    unfold publicData at data
    split at data
    · obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj data
      simp [Call.buffers]
    split at data
    · obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj data
      simp [Call.buffers]
    split at data
    · obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj data
      simp [Call.buffers]
    split at data
    · obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj data
      simp [Call.buffers]
    · contradiction

private theorem refBytes {c : Call} {p : Placement} {s final : Machine} (entry : Entry c p s)
    (memory : final.mem = referenceMemory c p s) : outputBytes c p s final := by
  intro i bound
  have byte := patchWord_byte s (p.physical c.counter) (reference c p s).1 i bound
  rw [show p.physical c.counter + BitVec.ofNat 64 i = p.physical (addressAt c.counter i) from
    (entry.writableContiguous i bound).symm] at byte
  change ((final.mem[(p.physical (addressAt c.counter i)).toNat]?).getD 0) = _
  rw [memory]
  unfold referenceMemory
  rw [byte]
  rfl

private theorem refFlags {c : Call} {p : Placement} {s prior final : Machine}
    (fp : FPControlKept s prior)
    (tail : TailResult c p prior final (reference c p s).1 (raisedFlags (reference c p s).2)) :
    accrued c p s final := by
  obtain ⟨control, status, cf, ms, resultF, resultM⟩ := tail.floating
  let raised := _get_Fcsr_FFLAGS control ||| raisedFlags (reference c p s).2
  have values := fflags_registers prior control status raised
  exact ⟨control, status, fp.1.symm.trans cf, fp.2.symm.trans ms, resultF.trans values.1, resultM.trans values.2⟩

private theorem outputWithPeers {c : Call} {p : Placement} {s final : Machine}
    (output : outputBytes c p s final) (writes : List (Address × BitVec 8))
    (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    outputBytes c p s (applyPeerWrites final writes) := by
  induction writes generalizing final with
  | nil => exact output
  | cons w rest ih =>
    apply ih ?_ (by intro item mem; exact safe item (by simp [mem]))
    intro i bound
    rw [view_patch_peer p final w.1 _ w.2 ((safe w (by simp)).buffers _ (by simp [Call.buffers]) i bound)]
    exact output i bound

private theorem flagsWithPeers {c : Call} {p : Placement} {s final : Machine}
    (flags : accrued c p s final) (writes : List (Address × BitVec 8)) :
    accrued c p s (applyPeerWrites final writes) := by
  obtain ⟨ctl, status, cRead, sRead, cf, ms⟩ := flags
  exact ⟨ctl, status, cRead, sRead, by simpa only [applyPeerWrites_regs] using cf,
    by simpa only [applyPeerWrites_regs] using ms⟩

private theorem checkedRun {c : Call} {p : Placement} {s : Machine} (entry : Entry c p s) :
    ∃ final, Closed c p s (callTrace c p s) final ∧ (callTrace c p s).length ≤ 130 ∧
      (callTrace c p s).length =
        ((runUntil sites 546 123 10 (loaded c p s)).map (fun result => result.1.length)).getD 0 + 7 ∧
      final.regs.get? .PC = some c.back ∧ final.regs.get? .x10 = some 0 ∧
      final.mem = referenceMemory c p s ∧ Stable p s final ∧ accrued c p s final := by
  obtain ⟨before, final, run, count, timing, mem, fp, stable, tail⟩ := run_entry entry
  have value := tail.memory.trans (patchWord_mem_congr before s (p.physical c.counter) _ mem)
  exact ⟨final, run, count, timing, tail.returned, tail.status, value, stable, refFlags fp tail⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro c p s entry
    obtain ⟨f, run, _, _, _, status, mem, _, _⟩ := checkedRun entry
    exact ⟨f, run.serial, status, mem, refBytes entry mem⟩
  · intro c p s entry
    obtain ⟨f, run, _, _, pc, status, _, stable, _⟩ := checkedRun entry
    exact ⟨f, run.serial, pc, status, stable.1.registers⟩
  · intro c p s entry
    obtain ⟨f, run, _, _, _, _, mem, stable, _⟩ := checkedRun entry
    exact ⟨f, run.serial, mem, stable.2, fun _ member => dataAllowed member⟩
  · intro c p s entry
    obtain ⟨f, run, bound, _, pc, _, _, _, _⟩ := checkedRun entry
    exact ⟨f, run.serial, pc, fun _ alternative => alternative.unique run.serial, run.serial.beforeReturn, bound⟩
  · intro c p s entry slots len safe
    obtain ⟨f, run, _, _, pc, status, mem, _, flags⟩ := checkedRun entry
    exact ⟨_, run.schedule slots len safe, outputWithPeers (refBytes entry mem) slots.flatten safe,
      by simpa only [applyPeerWrites_regs] using pc, by simpa only [applyPeerWrites_regs] using status,
      flagsWithPeers flags slots.flatten⟩
  · intro c p q s t es et a b threshold
    obtain ⟨fs, rs, _, _, _, _, _, _, _⟩ := checkedRun es
    obtain ⟨ft, rt, _, _, _, _, _, _, _⟩ := checkedRun et
    exact ⟨fs, ft, rs.serial, rt.serial, by simp only [callTrace, loaded, a, b, threshold]⟩
  · intro c p s entry
    obtain ⟨f, run, _, _, _, status, mem, stable, flags⟩ := checkedRun entry
    exact ⟨f, run.serial, mem, status, flags, stable.1.effects⟩
  · intro c p s entry
    obtain ⟨f, run, _, timing, _, _, _, _, _⟩ := checkedRun entry
    exact ⟨f, run.serial, timing⟩
  · intro c p s entry
    obtain ⟨f, run, _, _, _, _, _, stable, flags⟩ := checkedRun entry
    exact ⟨f, run.serial, stable, flags⟩

end Libp2p.Decay.RISCV64
