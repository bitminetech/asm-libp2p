import Requirements.McSentRISCV64Equal
import Proofs.McSentRISCV64Path
import Proofs.ShellPollSetRISCV64Boundary

namespace Libp2p.McSent.RISCV64
set_option linter.unusedSimpArgs false

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64
  (patchWord applyPeerWrites)
open Libp2p.ShellPollSet.RISCV64 (patchWord_outside)

private theorem return_pc {base stop : Address} {s t : Machine} {trace : List Observation}
    (run : FirstReturn base stop s trace t) : t.regs.get? .PC = some stop := by
  induction run with
  | done _ returned => exact returned
  | next _ _ _ _ _ _ _ _ ih => exact ih

private theorem fetch_injective {x y : Encoding} (same : Encoding.fetchResult x = Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [Encoding.fetchResult]

private theorem same_site {entries : List Site}
    (offsets : entries.Pairwise (fun a b => a.offset ≠ b.offset))
    {a b : Site} (left : a ∈ entries) (right : b ∈ entries) (offset : a.offset = b.offset) :
    a = b := by
  induction offsets with
  | nil => simp at left
  | @cons head rest distinct pairwise ih =>
    rw [List.mem_cons] at left right
    rcases left with rfl | left <;> rcases right with rfl | right
    · rfl
    · exact False.elim (distinct _ right offset)
    · exact False.elim (distinct _ left offset.symm)
    · exact ih left right

private theorem deterministic {base stop : Address} {s t : Machine} {trace : List Observation}
    (a : FirstReturn base stop s trace t) {u : Machine} {other : List Observation}
    (b : FirstReturn base stop s other u) : u = t ∧ other = trace := by
  induction a generalizing u other with
  | done _ returned =>
    cases b with
    | done => exact ⟨rfl,rfl⟩
    | next _ notReturned => exact False.elim (notReturned returned)
  | next site beforeReturn member pc fetched decoded retired tail ih =>
    cases b with
    | done _ returned => exact False.elim (beforeReturn returned)
    | next alternate _ _ _ fetched' decoded' retired' tail' =>
      have sameEncoding : site.encoding = alternate.encoding := by
        apply fetch_injective
        exact (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      rw [sameEncoding] at decoded retired
      have sameInstr := (EStateM.Result.ok.inj (decoded.symm.trans decoded')).1
      rw [sameInstr] at retired
      have sameState := (EStateM.Result.ok.inj (retired.symm.trans retired')).2
      cases sameState
      obtain ⟨ret, obs⟩ := ih tail'
      refine ⟨ret, ?_⟩
      rw [obs]
      have offsetPC := Option.some.inj (pc.symm.trans ‹_ = some (base + BitVec.ofNat 64 alternate.offset)›)
      have small : ∀ candidate ∈ sites, candidate.offset < 2^64 := by decide +kernel
      rw [BitVec.add_comm base _, BitVec.add_comm base _] at offsetPC
      have bits := congrArg (· - base) offsetPC
      simp only [BitVec.add_sub_cancel] at bits
      have sameOffset := congrArg BitVec.toNat bits
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (small site member),
        Nat.mod_eq_of_lt (small alternate ‹alternate ∈ sites›)] at sameOffset
      have sameSite : site = alternate := by
        exact same_site (by decide +kernel) member ‹alternate ∈ sites› sameOffset
      rw [sameSite]

private theorem slot_owned {c : Call} {p : Placement} {s : Machine} (entry : Entry c p s)
    (i : Nat) (fit : i < 8) : InOwned c (c.data.slot + BitVec.ofNat 64 i) := by
  refine .inl ⟨counterOffset c.data.peer + i, ?_, ?_⟩
  · have bound := (offset_fits entry.boundary.geometry).2
    omega
  · simp [CallData.slot, counterPtr, BitVec.ofNat_add, BitVec.add_assoc]

private theorem data_owned {c : Call} {p : Placement} {s : Machine} (entry : Entry c p s)
    {event : Observation} {wr : Bool} {address : Address} {width : Nat}
    (seen : event ∈ trace c) (data : event.data = some (wr, address, width))
    (i : Nat) (bound : i < width) : InOwned c (address + BitVec.ofNat 64 i) := by
  obtain ⟨site, _, rfl⟩ := List.mem_map.mp seen
  obtain ⟨index, fit⟩ := site
  have choices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 ∨ index = 6 ∨ index = 7 ∨ index = 8 ∨ index = 9 ∨ index = 10 ∨ index = 11 ∨ index = 12 ∨ index = 13 ∨ index = 14 ∨ index = 15 ∨ index = 16 ∨ index = 17 ∨ index = 18 ∨ index = 19 ∨ index = 20 ∨ index = 21 ∨ index = 22 ∨ index = 23 ∨ index = 24 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [projected, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at data
  all_goals obtain ⟨_, rfl, rfl⟩ := data
  · refine .inr (.inl ⟨8 + i, by omega, ?_⟩)
    rw [BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  · exact .inr (.inl ⟨i, by omega, rfl⟩)
  · exact slot_owned entry i bound
  · exact slot_owned entry i bound
  · exact .inr (.inr ⟨i, bound, rfl⟩)

private theorem write_frame {c : Call} {p : Placement} {s : Machine} (a : Address)
    (outside : ¬ WritablePhysical c p a) :
    (c.data.reference p.physical s).mem[a.toNat]? = s.mem[a.toNat]? := by
  unfold CallData.reference
  rw [patchWord_outside _ _ _ _ (fun i fit equal => outside (.inl ⟨i, fit, equal⟩))]
  by_cases yes : c.data.sends
  · rw [if_pos yes]
    exact patchWord_outside _ _ _ _ (fun i fit equal => outside (.inr ⟨yes, i, fit, equal⟩))
  · rw [if_neg yes]

private theorem public_trace {c d : Call} (same : PublicSame c d) : trace c = trace d := by
  have branchPath : path c.data = path d.data := by simp only [path, same.clampBranch, same.verdict]
  unfold trace callTrace
  rw [branchPath]
  have slot : c.data.slot = d.data.slot := by simp only [CallData.slot, same.state, same.peer]
  exact List.map_congr_left (fun i _ => by simp only [projected, same.base, same.input, same.output, slot])

private theorem invoke {c : Call} {p : Placement} {s : Machine} (entry : Entry c p s) :
    ∃ final, ClosedExecution c.base c.stop (PeerSafe c p) s (trace c) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧ final.mem = (c.data.reference p.physical s).mem :=
  sequential entry.boundary

private theorem concurrency : ConcurrencyClaim := by
  intro c p s entry slots size safe
  obtain ⟨serial, run, _, status, memory⟩ := invoke entry
  refine ⟨serial, run.serial, memory, run.schedule slots size safe, ?_, ?_⟩
  · simpa only [applyPeerWrites_regs] using return_pc run.serial
  · simpa only [applyPeerWrites_regs] using status

theorem equal : Equal requirements := by
  constructor
  · intro c p s entry
    obtain ⟨final, run, _, status, memory⟩ := invoke entry
    exact ⟨final, run.serial, status, memory⟩
  · intro c p s entry
    obtain ⟨final, run, stable, _, _⟩ := invoke entry
    exact ⟨final, run.serial, return_pc run.serial, stable.1.registers⟩
  · intro c p s entry
    obtain ⟨final, run, stable, _, memory⟩ := invoke entry
    refine ⟨final, run.serial, memory, stable.2, fun _ member _ _ _ access => data_owned entry member access, ?_⟩
    intro a outside
    rw [memory]
    exact write_frame a outside
  · intro c p s entry
    obtain ⟨final, run, _, _, _⟩ := invoke entry
    exact ⟨final, run.serial, return_pc run.serial, fun _ _ => deterministic run.serial⟩
  · exact concurrency
  · intro c d p q s t first second samePublic
    obtain ⟨sf, left, _, _, _⟩ := invoke first
    obtain ⟨tf, right, _, _, _⟩ := invoke second
    exact ⟨sf, tf, left.serial, right.serial, public_trace samePublic⟩
  · intro c p s entry
    obtain ⟨final, run, stable, status, memory⟩ := invoke entry
    exact ⟨final, run.serial, status, memory, stable.1⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro c p s entry
    obtain ⟨final, run, _, _, _⟩ := invoke entry
    refine ⟨final, run.serial, ?_⟩
    by_cases cap : c.data.config.toNat < 3 <;> by_cases yes : c.data.sends <;>
      simp [trace, callTrace, path, cap, yes]
  · intro c p s entry
    obtain ⟨final, run, stable, _, _⟩ := invoke entry
    exact ⟨final, run.serial, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩

#print axioms equal

end Libp2p.McSent.RISCV64
