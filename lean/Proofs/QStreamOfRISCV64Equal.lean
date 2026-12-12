import Requirements.QStreamOfRISCV64Equal
import Proofs.QStreamOfRISCV64
import Proofs.ShellPollSetRISCV64Boundary

namespace Libp2p.QStreamOf.RISCV64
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

private theorem owner_read {c : Call} {address : Address} {width : Nat} (read : Readable c address width)
    (i : Nat) (bound : i < width) : InOwned c (address + BitVec.ofNat 64 i) := by
  rcases reader_byte read i bound with ⟨k, hk, same⟩ | ⟨k, hk, same⟩
  · exact .inl ⟨k, hk, same⟩
  · exact .inr (.inl ⟨k, hk, same⟩)

private theorem data_owned {c : Call} {event : Observation} {wr : Bool} {address : Address} {width : Nat}
    (seen : event ∈ trace c) (data : event.data = some (wr, address, width))
    (i : Nat) (bound : i < width) : InOwned c (address + BitVec.ofNat 64 i) := by
  obtain ⟨site, member, rfl⟩ := List.mem_map.mp seen
  have permitted : (site = 9 → c.lookup.key < c.lookup.geometry.count) ∧
      (site = 16 → c.lookup.index.toNat < c.lookup.geometry.count) ∧
      (site = 18 → c.lookup.index.toNat < c.lookup.geometry.count ∧ c.lookup.live ≠ 0) := by
    by_cases m : c.lookup.key < c.lookup.geometry.count <;>
      by_cases r : c.lookup.index.toNat < c.lookup.geometry.count <;>
      by_cases a : c.lookup.live = 0#32 <;> by_cases k : c.lookup.id = c.lookup.handle <;>
      refine ⟨?_, ?_, ?_⟩ <;> intro eq <;> subst site <;>
        simp [path, m, r, a, k, List.mem_append] at member <;> simp_all
  obtain ⟨index, fit⟩ := site
  have choices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 ∨ index = 6 ∨ index = 7 ∨ index = 8 ∨ index = 9 ∨ index = 10 ∨ index = 11 ∨ index = 12 ∨ index = 13 ∨ index = 14 ∨ index = 15 ∨ index = 16 ∨ index = 17 ∨ index = 18 ∨ index = 19 ∨ index = 20 ∨ index = 21 ∨ index = 22 ∨ index = 23 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [expectedEvent, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at data
  all_goals obtain ⟨_, rfl, rfl⟩ := data
  · exact owner_read .input i bound
  · exact owner_read .count i bound
  · exact owner_read .map i bound
  · exact owner_read (.index (permitted.1 rfl)) i bound
  · exact owner_read .start i bound
  · exact owner_read (.live (permitted.2.1 rfl)) i bound
  · obtain ⟨r, live⟩ := permitted.2.2 rfl
    exact owner_read (.id r live) i bound
  · exact .inr (.inr ⟨i, bound, rfl⟩)

private theorem output_frame {c : Call} {p : Placement} {s : Machine} (a : Address)
    (outside : ¬ WritablePhysical c p a) :
    (resultState c p s).mem[a.toNat]? = s.mem[a.toNat]? :=
  patchWord_outside _ _ _ _ (fun i fit equal => outside ⟨i, fit, equal⟩)

private theorem public_trace {c d : Call} (samePublic : PublicSame c d) : trace c = trace d := by
  have key : c.lookup.key = d.lookup.key := congrArg QStreamBind.handleSlot samePublic.handle
  have branchPath : path c = path d := by
    simp [path, key, samePublic.count, samePublic.index, samePublic.live, samePublic.id, samePublic.handle]
  have slot : c.lookup.slot = d.lookup.slot := by
    simp [Lookup.slot, samePublic.start, samePublic.index]
  have map : c.lookup.mapWord = d.lookup.mapWord := by
    simp [Lookup.mapWord, samePublic.map, samePublic.handle]
  unfold trace
  rw [branchPath]
  apply List.map_congr_left
  intro i _
  simp only [expectedEvent, sitePC, samePublic.base, samePublic.input, samePublic.output,
    Call.countAddress, Call.startAddress, Call.mapFieldAddress, Call.mapAddress,
    Call.liveAddress, Call.idAddress, samePublic.state, slot, map]

private theorem invoke {c : Call} {p : Placement} {s : Machine} (entry : Entry c p s) :
    ∃ final, ClosedExecution c.base c.stop (PeerSafe c p) s (trace c) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧ final.mem = (resultState c p s).mem :=
  closed_refinement entry.boundary entry.loaded entry.pc entry.link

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
    by_cases m : c.lookup.key < c.lookup.geometry.count <;>
      by_cases r : c.lookup.index.toNat < c.lookup.geometry.count <;>
      by_cases a : c.lookup.live = 0#32 <;> by_cases k : c.lookup.id = c.lookup.handle <;>
      simp [trace, path, m, r, a, k]
  · intro c p s entry
    obtain ⟨final, run, stable, _, _⟩ := invoke entry
    exact ⟨final, run.serial, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩

#print axioms equal

end Libp2p.QStreamOf.RISCV64
