import Requirements.IdLessRISCV64Equal
import Proofs.IdLessRISCV64
import Proofs.ShellPollSetRISCV64Boundary

namespace Libp2p.IdLess.RISCV64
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

private theorem loopBounds (left right : List UInt8) (i : Nat) :
    (loopSites i left right).length ≤ 12 + 9 * min left.length right.length := by
  induction left generalizing right i with
  | nil => cases right <;> simp [loopSites, finishSites]
  | cons x xs ih =>
    cases right with
    | nil => simp [loopSites, finishSites]
    | cons y ys =>
      have rest := ih ys (i + 1)
      by_cases lt : x.toNat < y.toNat <;> by_cases gt : y.toNat < x.toNat <;>
        simp [loopSites, finishSites, lt, gt, Nat.add_min_add_right] <;> omega

private theorem notData (site : Fin 22 × Nat) (i : Nat) (less : Bool)
    (member : site ∈ ([6, 15] ++ finishSites less).map (·, i)) :
    ¬ (site.1.val = 7 ∨ site.1.val = 8) := by
  obtain ⟨k, membership, eq⟩ := List.mem_map.mp member
  have same := congrArg (fun v : Fin 22 × Nat => v.1.val) eq
  change k.val = site.1.val at same
  rw [← same]
  cases less <;> simp [finishSites] at membership <;>
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem loopFacts (left right : List UInt8) (i : Nat) (site : Fin 22 × Nat)
    (member : site ∈ loopSites i left right) :
    (site.1.val = 7 ∨ site.1.val = 8) → site.2 < i + min left.length right.length := by
  obtain ⟨site, index⟩ := site
  induction left generalizing right i with
  | nil =>
    cases right with
    | nil => intro h; exact False.elim (notData _ i false member h)
    | cons => intro h; exact False.elim (notData _ i true member h)
  | cons x xs ih =>
    cases right with
    | nil => intro h; exact False.elim (notData _ i false member h)
    | cons y ys =>
      by_cases lt : x.toNat < y.toNat
      · simp [loopSites, finishSites, lt] at member
        simp only [List.length_cons, Nat.add_min_add_right]
        omega
      · by_cases gt : y.toNat < x.toNat
        · simp [loopSites, finishSites, lt, gt] at member
          simp only [List.length_cons, Nat.add_min_add_right]
          omega
        · simp only [loopSites, lt, gt, if_false, List.mem_append] at member
          simp only [List.length_cons, Nat.add_min_add_right]
          rcases member with first | rest
          · simp at first
            omega
          · intro payload
            have bound := ih ys (i + 1) rest payload
            omega

private theorem onTrace (c : Call) (site : Fin 22 × Nat)
    (member : site ∈ (initialSites c).map (·, 0) ++ loopSites 0 c.input.left c.input.right) :
    (site.1.val = 7 ∨ site.1.val = 8) → site.2 < min c.input.left.length c.input.right.length := by
  obtain ⟨n, index⟩ := site
  rcases List.mem_append.mp member with first | rest
  · obtain ⟨k, member, eq⟩ := List.mem_map.mp first
    have initial : k.val < 6 := by
      by_cases smaller : c.input.left.length < c.input.right.length <;>
        simp [initialSites, smaller] at member <;>
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have same := congrArg (fun v : Fin 22 × Nat => v.1.val) eq
    change k.val = n.val at same
    intro h
    change n.val = 7 ∨ n.val = 8 at h
    omega
  · simpa only [Nat.zero_add] using loopFacts c.input.left c.input.right 0 (n, index) rest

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
    exact owner_read .leftLength i bound
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    exact owner_read .rightLength i bound
  · rename_i h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    exact owner_read (.left ⟨site.2, Nat.lt_of_lt_of_le (index (.inl h)) (Nat.min_le_left _ _)⟩) i bound
  · rename_i h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    exact owner_read (.right ⟨site.2, Nat.lt_of_lt_of_le (index (.inr h)) (Nat.min_le_right _ _)⟩) i bound
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    exact ⟨(c.output, 8), by simp [Call.args], i, bound, rfl⟩
  · contradiction

private theorem output_frame {c : Call} {p : Placement} {s : Machine} (a : Address)
    (outside : ¬ WritablePhysical c p a) :
    (resultState c p s).mem[a.toNat]? = s.mem[a.toNat]? :=
  patchWord_outside _ _ _ _ (fun i fit equal => outside ⟨i, fit, equal⟩)

private theorem public_trace {c d : Call} (samePublic : PublicSame c d) : trace c = trace d := by
  have path : ((initialSites c).map (·, 0) ++ loopSites 0 c.input.left c.input.right) =
      ((initialSites d).map (·, 0) ++ loopSites 0 d.input.left d.input.right) := by
    simp [initialSites, samePublic.input]
  unfold trace callTrace
  rw [path]
  apply List.map_congr_left
  intro i _
  simp only [eventAt, sitePC, samePublic.base, samePublic.left, samePublic.leftLength,
    samePublic.right, samePublic.rightLength, samePublic.output]

private theorem invoke {c : Call} {p : Placement} {s : Machine} (entry : Entry c p s) :
    ∃ final, ClosedExecution c.base c.stop (PeerSafe c p) s (trace c) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧ final.mem = (resultState c p s).mem := by
  obtain ⟨final, run, state⟩ := closed_refinement entry.boundary entry.loaded
  refine ⟨final, run, state.stable, state.status, ?_⟩
  rw [state.memory]
  unfold resultState Input.result
  split <;> rfl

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
    have loop := loopBounds c.input.left c.input.right 0
    have init : (initialSites c).length ≤ 6 := by
      by_cases less : c.input.left.length < c.input.right.length <;> simp [initialSites, less]
    simp only [trace, callTrace, List.length_map, List.length_append]
    omega
  · intro c p s entry
    obtain ⟨final, run, stable, _, _⟩ := invoke entry
    exact ⟨final, run.serial, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩

#print axioms equal

end Libp2p.IdLess.RISCV64
