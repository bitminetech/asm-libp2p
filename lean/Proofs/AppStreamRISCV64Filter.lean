import Proofs.AppStreamRISCV64Fields

noncomputable section

namespace Libp2p.AppStream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine executeScalar)
open MplexHeader.RISCV64 (Outside physicalApart)
open ConnHandle.RISCV64 (read_x1 read_x2 read_x5 write_x1 write_x5)
open VarintLength.RISCV64 (applyPeerWrites applyPeerWrites_regs put_peers region_contains_offset)

variable [placement : Placement] [inner : Stream.RISCV64.Placement]
variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 23}

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

def selection (c : Call) (p : Mapping) (s : Machine) : List (Fin 23) :=
  let slot := c.live p s
  [9] ++ (if slot = 0 then [] else
    [10,11,12,13] ++ (if c.wordAt p s (slot + kindField) = applicationKind then
      [14,15,16] ++ (if reported (c.wordAt p s (slot + flagsField)) then [] else [17])
    else [17]))

structure Selected (c : Call) (p : Mapping) (s t : Machine) : Prop where
  active : Active c p s t 18
  saved : Saved c p s t
  result : t.regs.get? .x7 = some (c.result p s)

theorem reject (b : Boundary c p s) (a : Active c p s t 17) (q : Saved c p s t)
    (no : c.result p s = 0#64) :
    ∃ u, Prefix c p (c.live p s) [17] t u ∧ Selected c p s u := by
  obtain ⟨edge, next⟩ := op17 b a
  refine ⟨_, .cons edge (.nil _), next, q.advance 17 .x7 _ (by decide), ?_⟩
  rw [no]
  exact advance_known _ _ _ _ _ (by decide)

theorem filterFlags (b : Boundary c p s) (a : Active c p s t 14) (q : Saved c p s t)
    (live : c.live p s ≠ 0) (kind : c.wordAt p s (c.live p s + kindField) = applicationKind)
    (addr : t.regs.get? .x5 = some (c.node + BitVec.ofNat 64 (c.live p s)))
    (value : t.regs.get? .x7 = some (BitVec.ofNat 64 (c.live p s))) :
    ∃ u, Prefix c p (c.live p s) ([14,15,16] ++
      (if reported (c.wordAt p s (c.live p s + flagsField)) then [] else [17])) t u ∧
      Selected c p s u := by
  let flags := c.wordAt p s (c.live p s + flagsField)
  let m := advanceRegister c.base 14 t .x28 flags
  let n := advanceRegister c.base 15 m .x28 (flags &&& 128#64)
  obtain ⟨e14, a15⟩ := op14 b a q live addr
  obtain ⟨e15, a16⟩ := op15 b a15 flags (advance_known _ _ _ _ _ (by decide))
  have br := check16 b a16 (flags &&& 128#64) (advance_known _ _ _ _ _ (by decide))
  obtain ⟨v, f⟩ := br
  have kept := ((q.advance 14 .x28 flags (by decide)).advance 15 .x28 (flags &&& 128#64) (by decide)).branch f
  have steps : Prefix c p (c.live p s) [14,15,16] t v := .cons e14 (.cons e15 (.cons f.edge (.nil _)))
  have ref : c.result p s = BitVec.ofNat 64 (visibleOffset (c.live p s) (c.wordAt p s)) := rfl
  by_cases marked : reported flags = true
  · have active := f.active
    rw [if_pos ((flagged flags).mpr marked)] at active
    rw [if_pos marked, List.append_nil]
    refine ⟨v, steps, active, kept, ?_⟩
    rw [f.regs _ (by decide) (by decide)]
    have saved7 : n.regs.get? .x7 = t.regs.get? .x7 :=
      (advance_other c.base 15 m .x28 .x7 _ (by decide) (by decide) (by decide)).trans
        (advance_other c.base 14 t .x28 .x7 _ (by decide) (by decide) (by decide))
    change n.regs.get? .x7 = _
    rw [saved7, value, ref]
    unfold flags at marked
    simp [visibleOffset, live, kind, marked]
  · have active := f.active
    rw [if_neg (fun nz => marked ((flagged flags).mp nz))] at active
    rw [if_neg marked]
    have none : c.result p s = 0#64 := by
      unfold flags at marked
      simp [ref, visibleOffset, marked]
    obtain ⟨w, done, chosen⟩ := reject b active kept none
    exact ⟨w, steps.append done, chosen⟩

theorem filterKind (b : Boundary c p s) (a : Active c p s t 10) (q : Saved c p s t)
    (live : c.live p s ≠ 0) (ptr : t.regs.get? .x5 = some c.node)
    (value : t.regs.get? .x7 = some (BitVec.ofNat 64 (c.live p s))) :
    ∃ u, Prefix c p (c.live p s) ([10,11,12,13] ++
      (if c.wordAt p s (c.live p s + kindField) = applicationKind then
        [14,15,16] ++ (if reported (c.wordAt p s (c.live p s + flagsField)) then [] else [17])
      else [17])) t u ∧ Selected c p s u := by
  let addr := c.node + BitVec.ofNat 64 (c.live p s)
  let kind := c.wordAt p s (c.live p s + kindField)
  let m := advanceRegister c.base 10 t .x5 addr
  let n := advanceRegister c.base 11 m .x28 kind
  let k := advanceRegister c.base 12 n .x29 applicationKind
  obtain ⟨e10, a11⟩ := op10 b a ptr value
  have q11 := q.advance 10 .x5 addr (by decide)
  have slot : m.regs.get? .x5 = some addr := advance_known _ _ _ _ _ (by decide)
  obtain ⟨e11, a12⟩ := op11 b a11 q11 live slot
  obtain ⟨e12, a13⟩ := op12 b a12
  have reg : k.regs.get? .x28 = some kind :=
    (advance_other c.base 12 n .x29 .x28 _ (by decide) (by decide) (by decide)).trans
      (advance_known c.base 11 m .x28 _ (by decide))
  obtain ⟨v, f⟩ := check13 b a13 kind reg (advance_known _ _ _ _ _ (by decide))
  have kept := ((q11.advance 11 .x28 kind (by decide)).advance 12 .x29 applicationKind (by decide)).branch f
  have steps : Prefix c p (c.live p s) [10,11,12,13] t v :=
    .cons e10 (.cons e11 (.cons e12 (.cons f.edge (.nil _))))
  have active := f.active
  by_cases app : kind = applicationKind
  · rw [if_neg (not_not_intro app)] at active
    rw [if_pos app]
    have pointer : v.regs.get? .x5 = some addr :=
      (f.regs _ (by decide) (by decide)).trans
        ((advance_other c.base 12 n .x29 .x5 _ (by decide) (by decide) (by decide)).trans
        ((advance_other c.base 11 m .x28 .x5 _ (by decide) (by decide) (by decide)).trans slot))
    have result : v.regs.get? .x7 = some (BitVec.ofNat 64 (c.live p s)) :=
      (f.regs _ (by decide) (by decide)).trans
        ((advance_other c.base 12 n .x29 .x7 _ (by decide) (by decide) (by decide)).trans
        ((advance_other c.base 11 m .x28 .x7 _ (by decide) (by decide) (by decide)).trans
        ((advance_other c.base 10 t .x5 .x7 _ (by decide) (by decide) (by decide)).trans value)))
    obtain ⟨w, done, chosen⟩ := filterFlags b active kept live app pointer result
    exact ⟨w, steps.append done, chosen⟩
  · rw [if_pos app] at active
    rw [if_neg app]
    have none : c.result p s = 0#64 := by
      change BitVec.ofNat 64 (visibleOffset (c.live p s) (c.wordAt p s)) = _
      unfold kind at app
      simp [visibleOffset, app]
    obtain ⟨w, done, chosen⟩ := reject b active kept none
    exact ⟨w, steps.append done, chosen⟩

theorem select (b : Boundary c p s) (a : Active c p s t 9) (q : Saved c p s t)
    (ptr : t.regs.get? .x5 = some c.node)
    (value : t.regs.get? .x7 = some (BitVec.ofNat 64 (c.live p s))) :
    ∃ u, Prefix c p (c.live p s) (selection c p s) t u ∧ Selected c p s u := by
  obtain ⟨v, f⟩ := check9 b a _ value
  have active := f.active
  have out := q.branch f
  have result := (f.regs .x7 (by decide) (by decide)).trans value
  unfold selection
  dsimp only
  by_cases empty : c.live p s = 0
  · rw [empty, if_pos rfl] at active
    rw [if_pos empty, List.append_nil]
    refine ⟨v, .cons f.edge (.nil _), active, out, ?_⟩
    change v.regs.get? .x7 = some (BitVec.ofNat 64 (visibleOffset (c.live p s) (c.wordAt p s)))
    rw [result, empty]
    simp [visibleOffset]
  · have limit := b.geometry.extentFits
    have fits := (liveOffset_geometry b.geometry (c.wordAt p s) (c.handle p s) empty).2
    change c.live p s + Stream.stride ≤ c.extent at fits
    have nz : BitVec.ofNat 64 (c.live p s) ≠ 0#64 := by
      intro z
      have n := congrArg BitVec.toNat z
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at n
      exact empty n
    rw [if_neg nz] at active
    rw [if_neg empty]
    obtain ⟨w, rest, chosen⟩ := filterKind b active out empty
      ((f.regs .x5 (by decide) (by decide)).trans ptr) result
    exact ⟨w, .cons f.edge rest, chosen⟩

end Libp2p.AppStream.RISCV64
