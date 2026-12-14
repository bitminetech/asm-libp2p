import Proofs.OnSentRISCV64Resume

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

open ShellSize.RISCV64 (execute_add execute_addi)

def path (c : Call) (p : Mapping) (s : Machine) (is : List (Fin 24)) : List Event :=
  is.map fun i => .wrapper (expected c p s i)

theorem ClosedPath.join {a d : List Event} (first : ClosedPath c p a s t) (last : ClosedPath c p d t u) :
    ClosedPath c p (a ++ d) s u := by
  induction first with
  | done => exact last
  | next edge _ ih => exact .next edge (ih last)

theorem baseAddress (b : Entry c p s) (a : AtSite c p s t 9) (saved : Saved c p s t)
    (ptr : t.regs.get? .x7 = some (BitVec.ofNat 64 (c.offset p s))) :
    ∃ v, ClosedPath c p (path c p s [9,10,11]) t v ∧ AtSite c p s v 12 ∧ Saved c p s v ∧
      v.regs.get? .x7 = some (c.stateWord (c.offset p s)) ∧ v.regs.get? .x11 = some c.input := by
  let d := advanceRegister c.base 9 t .x10 c.node
  let m := advanceRegister c.base 10 d .x11 c.input
  let v := advanceRegister c.base 11 m .x7 (c.stateWord (c.offset p s))
  have s9 : ClosedStep c p s 9 t d := by
    refine stackLoad b a saved 4 .x10 _ id (.Regidx 10) 0 rfl ?_ saved.node (fun _ => rfl) (by decide) ?_
    · exact BitVec.add_zero _
    · simp only [observed, expected, saved.sp, Option.map_some]
  have a10 : AtSite c p s d 10 := a.register _ _ rfl rfl
  have saved10 : Saved c p s d := saved.register _ (by decide)
  have s10 : ClosedStep c p s 10 d m := by
    refine stackLoad b a10 saved10 5 .x11 _ id (.Regidx 11) 8 rfl (stackPlus c 32 8)
      saved10.input (fun _ => rfl) (by decide) ?_
    simp only [observed, expected, saved10.sp, Option.map_some]
    exact congrArg (fun x => Observation.mk _ _ (some (x, (8 : Nat)))) (stackPlus c 32 8)
  have a11 : AtSite c p s m 11 := a10.register _ _ rfl rfl
  have saved11 : Saved c p s m := saved10.register _ (by decide)
  have get10 : d.regs.get? .x10 = some c.node := updated _ (by decide)
  have get7 : d.regs.get? .x7 = some (BitVec.ofNat 64 (c.offset p s)) :=
    (unchanged _ (by decide) (by decide) (by decide)).trans ptr
  have state : m.regs.get? .x10 = some c.node := (unchanged _ (by decide) (by decide) (by decide)).trans get10
  have off : m.regs.get? .x7 = some (BitVec.ofNat 64 (c.offset p s)) :=
    (unchanged _ (by decide) (by decide) (by decide)).trans get7
  have arg : m.regs.get? .x11 = some c.input := updated _ (by decide)
  have s11 : ClosedStep c p s 11 m v := by
    refine ClosedStep.writeRegister b a11.stable a11.loaded 11 a11.pc .x7 _ (by decide) rfl ?_
    intro u eq
    change (execute_RTYPE (.Regidx 10) (.Regidx 7) (.Regidx 7) .ADD).run u = _
    refine execute_add u _ _ _ _ _ _ (read7 u _ (read_prepared eq (by decide) off))
      (read10 u _ (read_prepared eq (by decide) state)) ?_
    rw [BitVec.add_comm]
    rfl
  exact ⟨v, register_chain s9 (register_chain s10 (register_chain s11 (.done _))),
    a11.register _ _ rfl rfl, saved11.register _ (by decide), updated _ (by decide),
    (unchanged _ (by decide) (by decide) (by decide)).trans arg⟩

def Call.field (c : Call) (p : Mapping) (s : Machine) := c.offset p s + inflightField
def Call.old (c : Call) (p : Mapping) (s : Machine) := c.wordsAt p s (c.field p s)
def Call.count (c : Call) (p : Mapping) (s : Machine) := (c.request p s).event.count

theorem update (h : c.offset p s ≠ 0) :
    c.change p s = some ⟨c.field p s, subtract (c.old p s) (c.count p s)⟩ :=
  reference_hit rfl h

theorem location (c : Call) (p : Mapping) (s : Machine) :
    c.stateWord (c.offset p s) + 144#64 = c.stateWord (c.field p s) := by
  simp only [Call.field, inflightField, Call.stateWord, BitVec.ofNat_add, BitVec.add_assoc]

theorem readValues (b : Entry c p s) (a : AtSite c p s t 12) (saved : Saved c p s t)
    (h : c.offset p s ≠ 0) (ptr : t.regs.get? .x7 = some (c.stateWord (c.offset p s)))
    (arg : t.regs.get? .x11 = some c.input) :
    ∃ v, ClosedPath c p (path c p s [12,13]) t v ∧ AtSite c p s v 14 ∧ Saved c p s v ∧
      v.regs.get? .x7 = some (c.stateWord (c.offset p s)) ∧
      v.regs.get? .x5 = some (c.old p s) ∧ v.regs.get? .x6 = some (c.count p s) := by
  obtain ⟨_, _, _, aligned, fits⟩ := update_slot (input := c.request p s) (words := c.wordsAt p s)
    (update h) b.geometry
  let d := advanceRegister c.base 12 t .x5 (c.old p s)
  let v := advanceRegister c.base 13 d .x6 (c.count p s)
  have span := stateWordSpan (offset := c.field p s) b.stateValid fits
  have s12 : ClosedStep c p s 12 t d := by
    refine ClosedStep.load b a.stable a.loaded 12 a.pc .x5 _ id (by decide)
      (.Regidx 7) (.Regidx 5) 144 rfl _ _ (location c p s)
      (.inr (.inr (.inr ⟨_,fits,aligned,rfl⟩))) (aligned_offset _ _ b.stateAligned aligned)
      (saved.read b.frameState span) ⟨c.state, by simp [Call.regions], span⟩
      (fun m eq => read7 m _ (read_prepared eq (by decide) ptr)) (fun _ => rfl) ?_
    simp only [observed, expected, ptr, update h, Option.map_some]
    exact congrArg (fun x => Observation.mk _ _ (some (x, (8 : Nat)))) (location c p s)
  have a13 : AtSite c p s d 13 := a.register _ _ rfl rfl
  have saved13 : Saved c p s d := saved.register _ (by decide)
  have ptr13 : d.regs.get? .x7 = some (c.stateWord (c.offset p s)) :=
    (unchanged _ (by decide) (by decide) (by decide)).trans ptr
  have old13 : d.regs.get? .x5 = some (c.old p s) := updated _ (by decide)
  have arg13 : d.regs.get? .x11 = some c.input := (unchanged _ (by decide) (by decide) (by decide)).trans arg
  have s13 : ClosedStep c p s 13 d v := by
    have ins := inputSpan b (k := 24) (by decide)
    refine ClosedStep.load b a13.stable a13.loaded 13 a13.pc .x6 _ id (by decide)
      (.Regidx 11) (.Regidx 6) 24 rfl c.input _ rfl (.inr (.inr (.inl rfl)))
      (aligned_offset _ 24 b.inputAligned (by decide)) (saved13.read b.frameInput ins)
      ⟨c.arg, by simp [Call.regions], ins⟩
      (fun m eq => read11 m _ (read_prepared eq (by decide) arg13)) (fun _ => rfl) ?_
    simp only [observed, expected, arg13, Option.map_some]
  exact ⟨v, register_chain s12 (register_chain s13 (.done _)), a13.register _ _ rfl rfl,
    saved13.register _ (by decide), (unchanged _ (by decide) (by decide) (by decide)).trans ptr13,
    (unchanged _ (by decide) (by decide) (by decide)).trans old13, updated _ (by decide)⟩

end Libp2p.OnSent.RISCV64
