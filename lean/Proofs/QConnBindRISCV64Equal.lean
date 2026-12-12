import Requirements.QConnBindRISCV64Equal
import Proofs.QConnBindRISCV64
import Proofs.ShellPollSetRISCV64Boundary

namespace Libp2p.QConnBind.RISCV64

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

private theorem owner_read {c : Call} {address : Address} (read : Readable c address 8)
    (i : Nat) (bound : i < 8) : InOwned c (address + BitVec.ofNat 64 i) := by
  rcases reader_byte read i bound with ⟨k, hk, same⟩ | ⟨k, hk, same⟩
  · exact Or.inl ⟨k, hk, same⟩
  · exact Or.inr ⟨k, hk, same⟩

private theorem owner_handle (c : Call) (i : Nat) (inside : i < 8) :
    InOwned c (c.handleAddress + BitVec.ofNat 64 i) := by
  have h := (handle_fits c.binding.layout c.binding.inTable).1
  have m := c.binding.layout.mapFits
  refine Or.inl ⟨handleOffset c.binding.geometry c.binding.index + i, by omega, ?_⟩
  exact address_offset _ _ _

private theorem owner_map (c : Call) (within : c.binding.key < c.binding.geometry.count)
    (i : Nat) (inside : i < 4) : InOwned c (c.mapAddress + BitVec.ofNat 64 i) := by
  have h := (map_fits c.binding.layout within).1
  refine Or.inl ⟨mapOffset c.binding.map c.binding.handle + i, by omega, ?_⟩
  exact address_offset _ _ _

set_option maxRecDepth 7000 in
private theorem data_owned {c : Call} {event : Observation} {wr : Bool} {address : Address} {width : Nat}
    (seen : event ∈ trace c) (data : event.data = some (wr, address, width))
    (i : Nat) (bound : i < width) : InOwned c (address + BitVec.ofNat 64 i) := by
  obtain ⟨site, member, rfl⟩ := List.mem_map.mp seen
  obtain ⟨index, fit⟩ := site
  have choices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 ∨ index = 6 ∨ index = 7 ∨ index = 8 ∨ index = 9 ∨ index = 10 ∨ index = 11 ∨ index = 12 ∨ index = 13 ∨ index = 14 ∨ index = 15 ∨ index = 16 ∨ index = 17 ∨ index = 18 ∨ index = 19 ∨ index = 20 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [expectedEvent, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at data
  all_goals obtain ⟨_, rfl, rfl⟩ := data
  · exact owner_read ⟨rfl, .inl rfl⟩ i bound
  · exact owner_read ⟨rfl, .inr (.inl rfl)⟩ i bound
  · exact owner_handle c i bound
  · exact owner_read ⟨rfl, .inr (.inr (.inl rfl))⟩ i bound
  · exact owner_read ⟨rfl, .inr (.inr (.inr (.inl rfl)))⟩ i bound
  · exact owner_read ⟨rfl, .inr (.inr (.inr (.inr rfl)))⟩ i bound
  · apply owner_map c _ i bound
    by_cases within : c.binding.key < c.binding.geometry.count
    · exact within
    · exfalso
      have skip : c.binding.writesMap = false := by simp [Binding.writesMap, within]
      simp [path, skip] at member

private theorem output_frame {c : Call} {p : Placement} {s : Machine} (a : Address)
    (outside : ¬ WritablePhysical c p a) :
    (resultState c p s).mem[a.toNat]? = s.mem[a.toNat]? := by
  have handle : ∀ i < 8, a ≠ p.physical c.handleAddress + BitVec.ofNat 64 i :=
    fun i h equal => outside (.inl ⟨i, h, equal⟩)
  unfold resultState
  split
  · rename_i within
    have map : ∀ i < 4, a ≠ p.physical c.mapAddress + BitVec.ofNat 64 i :=
      fun i h equal => outside (.inr ⟨within, i, h, equal⟩)
    rw [patchU32_outside _ _ _ _ map, patchWord_outside _ _ _ _ handle]
  · exact patchWord_outside _ _ _ _ handle

private theorem public_trace {c d : Call} (samePublic : PublicSame c d) : trace c = trace d := by
  have branch : c.binding.writesMap = d.binding.writesMap := by
    simp only [Binding.writesMap, samePublic.key, samePublic.count]
  have branchPath : path c = path d := by simp only [path, branch]
  have handle : c.handleAddress = d.handleAddress := by
    simp only [Call.handleAddress, handleOffset, samePublic.state, samePublic.start, samePublic.index]
  have map : c.mapAddress = d.mapAddress := by
    change c.state + BitVec.ofNat 64 (c.binding.map + c.binding.key * mapStride) =
      d.state + BitVec.ofNat 64 (d.binding.map + d.binding.key * mapStride)
    rw [samePublic.state, samePublic.map, samePublic.key]
  unfold trace
  rw [branchPath]
  apply List.map_congr_left
  intro i _
  simp only [expectedEvent, sitePC, samePublic.base, samePublic.input, Call.countAddress, Call.startAddress,
    Call.mapFieldAddress, samePublic.state, handle, map]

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
    cases mode : c.binding.writesMap <;> simp [trace, path, mode]
  · intro c p s entry
    obtain ⟨final, run, stable, _, _⟩ := invoke entry
    exact ⟨final, run.serial, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩

#print axioms equal

end Libp2p.QConnBind.RISCV64
