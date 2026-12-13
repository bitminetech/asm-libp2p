import Requirements.NoiseOutRISCV64Equal
import Proofs.NoiseOutRISCV64
import Proofs.ShellPollSetRISCV64Boundary

namespace Libp2p.NoiseOut.RISCV64
set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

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
    (i : Nat) (bound : i < width) : InOwned c (address + BitVec.ofNat 64 i) :=
  reader_byte read i bound

private theorem owner_write {c : Call} {address : Address} (write : Writable c address)
    (i : Nat) (bound : i < 8) : InOwned c (address + BitVec.ofNat 64 i) :=
  writable_byte write i bound

private theorem data_owned {c : Call} {event : Observation} {wr : Bool} {address : Address} {width : Nat}
    (seen : event ∈ trace c) (data : event.data = some (wr, address, width))
    (i : Nat) (bound : i < width) : InOwned c (address + BitVec.ofNat 64 i) := by
  obtain ⟨site, _, rfl⟩ := List.mem_map.mp seen
  dsimp only [eventAt] at data
  split at data
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    exact owner_read ⟨rfl, Or.inr (Or.inl rfl)⟩ i bound
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    exact owner_read ⟨rfl, Or.inl rfl⟩ i bound
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    exact owner_write (Or.inl rfl) i bound
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    exact owner_read ⟨rfl, Or.inr (Or.inr rfl)⟩ i bound
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    exact owner_write (Or.inr (Or.inl rfl)) i bound
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    exact owner_write (Or.inr (Or.inr rfl)) i bound
  · contradiction

private theorem output_frame {c : Call} {p : Placement} {s : Machine} (a : Address)
    (outside : ¬ WritablePhysical c p a) :
    (resultState c p s).mem[a.toNat]? = s.mem[a.toNat]? := by
  have frame (t : Machine) (addr val : Address) (write : Writable c addr) :
      (patchWord t (p.physical addr) val).mem[a.toNat]? = t.mem[a.toNat]? :=
    patchWord_outside _ _ _ _ (fun i fit equal => outside ⟨addr, write, i, fit, equal⟩)
  unfold resultState
  cases reserve c.lengths c.transport c.request.toNat with
  | full => rfl
  | reserved offset next =>
    cases c.transport <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      rw [frame _ _ _ (Or.inr (Or.inr rfl))] <;> try rw [frame _ _ _ (Or.inr (Or.inl rfl))]
    all_goals exact frame _ _ _ (Or.inl rfl)

private theorem public_trace {c d : Call} (samePublic : PublicSame c d) : trace c = trace d := by
  have path : callSites c = callSites d := by
    simp only [callSites, samePublic.used, samePublic.request, samePublic.transport]
  unfold trace callTrace
  rw [path]
  apply List.map_congr_left
  intro i _
  simp only [eventAt, sitePC, samePublic.base, samePublic.input, samePublic.output, samePublic.connection]

private theorem status_short {c : Call} {p : Placement} {s : Machine}
    (valid : Valid c.lengths) (status : statusWord c = 1) : (resultState c p s).mem = s.mem := by
  have excess : capacity - c.used.toNat < c.request.toNat := by
    unfold statusWord at status
    split at status
    · contradiction
    · omega
  rw [resultState, shortage c.lengths c.transport c.request.toNat valid excess]

private theorem invoke {c : Call} {p : Placement} {s : Machine} (entry : Entry c p s) :
    ∃ final, ClosedExecution c.base c.stop (PeerSafe c p) s (trace c) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some (statusWord c) ∧ final.mem = (resultState c p s).mem := by
  obtain ⟨final, run, stable, status, mem⟩ := closed_refinement entry.boundary entry.loaded
  exact ⟨final, run, stable, status, mem⟩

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
    exact ⟨final, run.serial, status, memory, fun short => memory.trans (status_short entry.boundary.valid short)⟩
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
    unfold trace callTrace callSites statusWord
    by_cases fit : c.request.toNat ≤ capacity - c.used.toNat
    · cases mode : c.transport <;> simp [fit, mode]
    · simp [fit]
  · intro c p s entry
    obtain ⟨final, run, stable, _, _⟩ := invoke entry
    exact ⟨final, run.serial, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩

#print axioms equal

end Libp2p.NoiseOut.RISCV64
