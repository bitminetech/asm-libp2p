import Proofs.OnSentRISCV64Write

noncomputable section

namespace Libp2p.OnSent.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine Observation)
open MplexHeader.RISCV64 (Outside physicalApart mapped_saved_word mapped_outside_word)
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset applyPeerWrites)

set_option maxRecDepth 200000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 24}

theorem offsetBound (e : Entry c p s) : c.offset p s < 2^64 := by
  unfold Call.offset Conn.lookup
  dsimp only
  have bound := e.geometry.inState
  have fits := e.geometry.extentFits
  unfold Conn.stride at *
  split
  · split <;> omega
  · omega

theorem body (e : Entry c p s) (at8 : AtSite c p s t 8) (saved : Saved c p s t)
    (off : t.regs.get? .x7 = some (BitVec.ofNat 64 (c.offset p s))) :
    ∃ v, ClosedRun c p (path c p s (List.drop 1 (suffix c p s))) t v ∧ Returned c p s v := by
  obtain ⟨m, f⟩ := checkMiss e at8 _ off
  have save := saved.flow f
  have eq : BitVec.ofNat 64 (c.offset p s) = 0#64 ↔ c.offset p s = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (offsetBound e)]
    rfl
  by_cases zero : c.offset p s = 0
  · rw [if_pos (eq.mpr zero)] at f
    obtain ⟨d, edge, ready⟩ := miss e f.active save zero
    obtain ⟨v, last, ok⟩ := epilogue e ready
    have none : c.change p s = Option.none := (reference_miss zero).1
    rw [suffix, none]
    exact ⟨v, .next (fun w h => f.edge.edge w h) (.next (fun w h => edge.edge w h) last), ok⟩
  · rw [if_neg (mt eq.mp zero)] at f
    have ptr := (f.regs .x7 (by decide) (by decide)).trans off
    obtain ⟨d, startPath, a12, saved12, addr, arg⟩ := baseAddress e f.active save ptr
    obtain ⟨k, loads, a14, saved14, ptr14, old, count⟩ := readValues e a12 saved12 zero addr arg
    obtain ⟨z, sat, a16, saved16, ptr16, old16, count16⟩ := clamp e a14 saved14 ptr14 old count
    obtain ⟨q, committed, ready⟩ := commit e a16 saved16 zero ptr16 old16 count16
    obtain ⟨v, last, ok⟩ := epilogue e ready
    have tail := startPath.concat (loads.concat (sat.concat (committed.concat last)))
    have form : path c p s (List.drop 1 (suffix c p s)) =
        .wrapper (expected c p s 8) :: (path c p s [9,10,11] ++ (path c p s [12,13] ++
          (path c p s (clampPath c p s) ++ (path c p s [16,17,18,19] ++ path c p s [21,22,23])))) := by
      rw [suffix, update zero]
      by_cases small : smaller c p s <;>
        simp only [clampPath, smaller, Call.count, Call.old] at small ⊢ <;>
        simp only [small, if_true, if_false] <;> rfl
    rw [form]
    exact ⟨v, .next (fun w h => f.edge.edge w h) tail, ok⟩

theorem traced_execution (e : Entry c p s) :
    ∃ v, ClosedRun c p (fullTrace c p s) s v ∧ Returned c p s v := by
  obtain ⟨t, call⟩ := setup_run e
  obtain ⟨u, ran, stable, pc, sp, value, frame⟩ := checkedConn e call
  obtain ⟨d, edge, here, saved, off⟩ := resume e call stable pc sp value frame
  obtain ⟨v, endRun, ok⟩ := body e here saved off
  have finish : ClosedRun c p (path c p s (suffix c p s)) u v := by
    have first : suffix c p s = 7 :: List.drop 1 (suffix c p s) := rfl
    rw [first]
    exact .next (fun w h => edge.edge w h) endRun
  refine ⟨v, ?_, ok⟩
  rw [fullTrace, List.append_assoc, invocationTrace e call]
  exact call.ran.concat (liftConn e ran finish)

end Libp2p.OnSent.RISCV64
