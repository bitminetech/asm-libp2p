import Requirements.HashRISCV64Equal
import Proofs.HashRISCV64
import Proofs.ShellPollSetRISCV64Boundary

namespace Libp2p.Hash.RISCV64
set_option linter.unusedSimpArgs false

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64
  (patchWord applyPeerWrites view_patch_peer patchWord_byte address_offset region_contains_offset)
open Libp2p.ShellPollSet.RISCV64 (patchWord_outside)

private theorem return_pc {base stop : Address} {s t : Machine} {trace : List Observation}
    (run : FirstReturn base stop s trace t) : t.regs.get? .PC = some stop := by
  induction run with
  | done _ returned => exact returned
  | next _ _ _ _ _ _ _ _ ih => exact ih

private theorem fetch_injective {x y : Encoding} (same : Encoding.fetchResult x = Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [Encoding.fetchResult]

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
      simp only [observe, sameEncoding, sameOffset]

private theorem loopLength (i n : Nat) : (loopSites i n).length = 4 + 7 * n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [loopSites, ih]; omega

private theorem loopFacts (i n : Nat) (site : Fin 22 × Nat)
    (member : site ∈ loopSites i n) (byte : site.1.val = 13) : site.2 < i + n := by
  induction n generalizing i with
  | zero =>
    obtain ⟨k, h, rfl⟩ := List.mem_map.mp member
    simp [loopSites] at h
    rcases h with rfl | rfl | rfl | rfl
    · change (12 : Nat) = 13 at byte; omega
    · change (19 : Nat) = 13 at byte; omega
    · change (20 : Nat) = 13 at byte; omega
    · change (21 : Nat) = 13 at byte; omega
  | succ n ih =>
    simp only [loopSites, List.mem_append] at member
    rcases member with first | rest
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp first
      omega
    · have b := ih (i + 1) rest
      omega

private theorem onTrace (c : Call) (site : Fin 22 × Nat)
    (member : site ∈ initialSites.map (·, 0) ++ loopSites 0 c.input.length)
    (byte : site.1.val = 13) : site.2 < c.input.length := by
  rcases List.mem_append.mp member with first | rest
  · obtain ⟨k, h, rfl⟩ := List.mem_map.mp first
    simp [initialSites] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
  · simpa only [Nat.zero_add] using loopFacts 0 c.input.length site rest byte

private theorem owner_read {c : Call} {address : Address} {width : Nat} (read : Readable c address width)
    (i : Nat) (bound : i < width) : InOwned c (address + BitVec.ofNat 64 i) := by
  obtain ⟨buffer, member, j, fits, eq⟩ := reader_byte read i bound
  exact ⟨buffer, List.mem_of_mem_take member, j, fits, eq⟩

private theorem data_owned {c : Call} {event : Observation} {wr : Bool} {address : Address} {width : Nat}
    (seen : event ∈ trace c) (data : event.data = some (wr, address, width))
    (i : Nat) (bound : i < width) : InOwned c (address + BitVec.ofNat 64 i) := by
  obtain ⟨site, member, rfl⟩ := List.mem_map.mp seen
  have index := onTrace c site member
  dsimp only [eventAt] at data
  split at data
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    exact owner_read .count i bound
  · rename_i h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    exact owner_read (.byte ⟨site.2, index h⟩) i bound
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    exact ⟨(c.output, 8), by simp [Call.args], i, bound, rfl⟩
  · contradiction

private theorem output_frame {c : Call} {p : Placement} {s : Machine} (a : Address)
    (outside : ¬ WritablePhysical c p a) :
    (resultState c p s).mem[a.toNat]? = s.mem[a.toNat]? :=
  patchWord_outside _ _ _ _ (fun i fit equal => outside ⟨i, fit, equal⟩)

private theorem public_trace {c d : Call} (samePublic : PublicSame c d) : trace c = trace d := by
  unfold trace callTrace
  rw [samePublic.countValue]
  apply List.map_congr_left
  intro i _
  simp only [eventAt, sitePC, samePublic.base, samePublic.bytes, samePublic.count, samePublic.output]


private theorem invoke {c : Call} {p : Placement} {s : Machine} (entry : Entry c p s) :
    ∃ final, ClosedExecution c.base c.stop (PeerSafe c p) s (trace c) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧ final.mem = (resultState c p s).mem := by
  obtain ⟨final, run, state⟩ := closed_refinement entry.boundary entry.loaded
  refine ⟨final, run, state.stable, state.status, ?_⟩
  exact state.memory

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
    refine ⟨final, run.serial, memory, stable.2, fun _ member _ _ _ access => data_owned member access, ?_⟩
    intro a outside
    rw [memory]
    exact output_frame a outside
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
    simp only [trace, callTrace, List.length_map, List.length_append]
    rw [loopLength]
    change 12 + (4 + 7 * c.input.length) ≤ _
    omega
  · intro c p s entry
    obtain ⟨final, run, stable, _, _⟩ := invoke entry
    exact ⟨final, run.serial, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩

#print axioms equal

end Libp2p.Hash.RISCV64
