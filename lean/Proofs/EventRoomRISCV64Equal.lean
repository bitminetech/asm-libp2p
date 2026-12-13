import Requirements.EventRoomRISCV64Equal
import Proofs.EventRoomRISCV64
import Proofs.ShellPollSetRISCV64Boundary

namespace Libp2p.EventRoom.RISCV64
set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000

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

private theorem pathFacts (c : Call) :
    (∀ i ∈ callSites c, i.val = 6 ∨ i.val = 8 → c.kind = 24) ∧
      (17 ∈ callSites c → c.kind = 4) := by
  by_cases a : c.kind = 24#64
  · simp [callSites, a]
    split <;> decide
  by_cases b : c.kind = 4#64
  · simp [callSites, a, b] <;> decide
  by_cases d : c.kind = 21#64
  · simp [callSites, a, b, d] <;> decide
  by_cases e : c.kind = 6#64
  · simp [callSites, a, b, d, e] <;> decide
  by_cases f : c.kind = 3#64
  · simp [callSites, a, b, d, e, f] <;> decide
  by_cases g : c.kind = 8#64
  · simp [callSites, a, b, d, e, f, g] <;> decide
  · simp [callSites, a, b, d, e, f, g] <;> decide

private theorem owner_read {c : Call} {address : Address} {width : Nat} (read : Readable c address width)
    (i : Nat) (bound : i < width) : InOwned c (address + BitVec.ofNat 64 i) := by
  obtain ⟨buffer, member, j, fits, eq⟩ := reader_byte read i bound
  exact ⟨buffer, List.mem_of_mem_take member, j, fits, eq⟩

private theorem data_owned {c : Call} {p : Placement} {s : Machine} (b : Boundary c p s)
    {event : Observation} {wr : Bool} {address : Address} {width : Nat}
    (seen : event ∈ trace c) (data : event.data = some (wr, address, width))
    (i : Nat) (bound : i < width) : InOwned c (address + BitVec.ofNat 64 i) := by
  obtain ⟨site, member, rfl⟩ := List.mem_map.mp seen
  have header : 16 ≤ c.size.toNat := b.valid.event.header
  have fixed : 2008 ≤ c.stateSize.toNat := b.valid.fixed
  dsimp only [eventAt] at data
  split at data
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    exact owner_read (inputGrant 8 (by decide) header) i bound
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    have grant := inputGrant (c := c) 0 (by decide) (by omega)
    exact owner_read (by simpa [atByte, BitVec.add_zero] using grant) i bound
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    exact owner_read (stateGrant 1504 (by decide) (by omega)) i bound
  · rename_i h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    have tag := (pathFacts c).1 _ member (.inl h)
    have grant := queueGrant b tag 0 (by decide) (by decide)
    exact owner_read (by simpa [atByte, BitVec.add_zero] using grant) i bound
  · rename_i h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    have tag := (pathFacts c).1 _ member (.inr h)
    exact owner_read (queueGrant b tag 16 (by decide) (by decide)) i bound
  · rename_i h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    have siteEq : site = (17 : Fin 39) := Fin.eq_of_val_eq h
    have tag := (pathFacts c).2 (siteEq ▸ member)
    have fits := (b.valid.event.received ((kindNat _ 4 (by decide)).mpr tag)).1
    change 32 + c.count.toNat ≤ c.size.toNat at fits
    exact owner_read (inputGrant 24 (by decide) (by omega)) i bound
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    exact owner_read (stateGrant 1336 (by decide) (by omega)) i bound
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj data)
    exact ⟨(c.output, 8), by simp [Call.args], i, bound, rfl⟩
  · contradiction

private theorem output_frame {c : Call} {p : Placement} {s : Machine} (a : Address)
    (outside : ¬ WritablePhysical c p a) :
    (resultState c p s).mem[a.toNat]? = s.mem[a.toNat]? :=
  patchWord_outside _ _ _ _ (fun i fit equal => outside ⟨i, fit, equal⟩)

private theorem public_trace {c d : Call} (samePublic : PublicSame c d) : trace c = trace d := by
  have path : callSites c = callSites d := by
    by_cases tag : c.kind = 24#64
    · have other := samePublic.kind.symm.trans tag
      by_cases enough : c.enough
      · simp [callSites, tag, other, enough, (samePublic.capacity tag).mp enough]
      · have notEnough : ¬ d.enough := fun h => enough ((samePublic.capacity tag).mpr h)
        simp [callSites, tag, other, enough, notEnough]
    · have other : d.kind ≠ 24#64 := fun h => tag (samePublic.kind.trans h)
      unfold callSites
      rw [if_neg (show c.kind ≠ (24 : Address) from tag),
        if_neg (show d.kind ≠ (24 : Address) from other), samePublic.kind]
  unfold trace callTrace
  rw [← path]
  apply List.map_congr_left
  intro i member
  have queues := (pathFacts c).1 _ member
  simp only [eventAt, sitePC, samePublic.base, samePublic.state, samePublic.input, samePublic.output]
  split <;> try rfl
  · rename_i h
    rw [samePublic.queue (queues (.inl h))]
  · rename_i h
    rw [samePublic.queue (queues (.inr h))]

private theorem invoke {c : Call} {p : Placement} {s : Machine} (entry : Entry c p s) :
    ∃ final, ClosedExecution c.base c.stop (PeerSafe c p) s (trace c) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧ final.mem = (resultState c p s).mem := by
  obtain ⟨final, run, stable, status, _, mem⟩ := closed_refinement entry.boundary entry.loaded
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
    exact ⟨final, run.serial, status, memory, entry.boundary.valid.resultFits⟩
  · intro c p s entry
    obtain ⟨final, run, stable, _, _⟩ := invoke entry
    exact ⟨final, run.serial, return_pc run.serial, stable.1.registers⟩
  · intro c p s entry
    obtain ⟨final, run, stable, _, memory⟩ := invoke entry
    refine ⟨final, run.serial, memory, stable.2, fun _ member _ _ _ access => data_owned entry.boundary member access, ?_⟩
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
    unfold trace callTrace callSites
    simp only [List.length_map, List.length_append, List.length_cons, List.length_nil]
    repeat' (first | decide | split)
  · intro c p s entry
    obtain ⟨final, run, stable, _, _⟩ := invoke entry
    exact ⟨final, run.serial, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩

#print axioms equal

end Libp2p.EventRoom.RISCV64
