import Requirements.QEventRISCV64Equal
import Proofs.QEventRISCV64
import Proofs.ShellPollSetRISCV64Boundary

namespace Libp2p.QEvent.RISCV64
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

private theorem owner_read {c : Call} {address : Address} {width : Nat}
    (layout : c.request.Layout) (read : Readable c address width)
    (i : Nat) (bound : i < width) : InOwned c (address + BitVec.ofNat 64 i) := by
  rcases reader_byte layout read i bound with ⟨k, hk, same⟩ | ⟨k, hk, same⟩
  · exact .inl ⟨k, hk, same⟩
  · exact .inr (.inl ⟨k, hk, same⟩)

private theorem owner_write {c : Call} {address : Address}
    (layout : c.request.Layout) (fits : c.request.enough) (write : Writable c address)
    (i : Nat) (bound : i < 8) : InOwned c (address + BitVec.ofNat 64 i) := by
  rcases writer_byte layout fits write i bound with ⟨k, hk, same⟩ | rfl
  · exact .inl ⟨k, hk, same⟩
  · exact .inr (.inr ⟨i, bound, rfl⟩)

private theorem data_owned {c : Call} {event : Observation} {wr : Bool} {address : Address} {width : Nat}
    (layout : c.request.Layout) (seen : event ∈ trace c) (data : event.data = some (wr, address, width))
    (i : Nat) (bound : i < width) : InOwned c (address + BitVec.ofNat 64 i) := by
  obtain ⟨site, member, rfl⟩ := List.mem_map.mp seen
  have fitsForWrites (atWrite : site.val = 10 ∨ site.val = 12 ∨ site.val = 13 ∨ site.val = 14 ∨ site.val = 15) :
      c.request.enough := by
    by_cases fits : c.request.enough
    · exact fits
    · simp [path, fits] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact False.elim ((by decide : ¬ _) atWrite)
  obtain ⟨index, fit⟩ := site
  have choices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 ∨ index = 6 ∨ index = 7 ∨ index = 8 ∨ index = 9 ∨ index = 10 ∨ index = 11 ∨ index = 12 ∨ index = 13 ∨ index = 14 ∨ index = 15 ∨ index = 16 ∨ index = 17 ∨ index = 18 ∨ index = 19 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [expectedEvent, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at data
  all_goals obtain ⟨_, rfl, rfl⟩ := data
  · exact owner_read layout .kind i bound
  · exact owner_read layout .size i bound
  · exact owner_read layout .extent i bound
  · exact owner_read layout .count i bound
  · exact owner_write layout (fitsForWrites (Or.inl rfl)) .count i bound
  · exact owner_write layout (fitsForWrites (Or.inr (Or.inl rfl))) .last i bound
  · exact owner_write layout (fitsForWrites (Or.inr (Or.inr (Or.inl rfl)))) .size i bound
  · exact owner_write layout (fitsForWrites (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) .kind i bound
  · exact owner_write layout (fitsForWrites (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) .output i bound

private theorem result_frame {c : Call} {p : Placement} {s : Machine} (a : Address)
    (outside : ¬ WritablePhysical c p a) :
    (resultState c p s).mem[a.toNat]? = s.mem[a.toNat]? := by
  by_cases fits : c.request.enough
  · have untouched (ptr : Address) (slot : Writable c ptr) (i : Nat) (hi : i < 8) :
        a ≠ p.physical ptr + BitVec.ofNat 64 i := fun equal => outside ⟨fits, ptr, slot, i, hi, equal⟩
    simp only [resultState, reference, if_pos fits]
    rw [patchWord_outside _ _ _ _ (untouched _ .output),
      patchWord_outside _ _ _ _ (untouched _ .kind),
      patchWord_outside _ _ _ _ (untouched _ .size),
      patchWord_outside _ _ _ _ (untouched _ .last),
      patchWord_outside _ _ _ _ (untouched _ .count)]
  · simp [resultState, reference, fits]

private theorem public_trace {c d : Call} (samePublic : PublicSame c d) : trace c = trace d := by
  have branchPath : path c = path d := by
    simp [path, Reservation.enough, samePublic.extent, samePublic.count, samePublic.request]
  have offset : c.request.offset = d.request.offset := by
    simp [Reservation.offset, samePublic.count]
  have last : c.request.last = d.request.last := by
    simp [Reservation.last, offset, samePublic.request]
  unfold trace
  rw [branchPath]
  apply List.map_congr_left
  intro i _
  simp only [expectedEvent, sitePC, samePublic.base, samePublic.input, samePublic.output,
    Call.atState, samePublic.state, offset, last]

private theorem invoke {c : Call} {p : Placement} {s : Machine} (entry : Entry c p s) :
    ∃ final, ClosedExecution c.base c.stop (PeerSafe c p) s (trace c) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some (status c.request) ∧ final.mem = (resultState c p s).mem :=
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
    refine ⟨final, run.serial, memory, stable.2, fun _ member _ _ _ access => data_owned entry.boundary.layout member access, ?_⟩
    intro a outside
    rw [memory]
    exact result_frame a outside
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
    by_cases fits : c.request.enough <;> simp [trace, path, fits]
  · intro c p s entry
    obtain ⟨final, run, stable, _, _⟩ := invoke entry
    exact ⟨final, run.serial, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩

#print axioms equal

end Libp2p.QEvent.RISCV64
