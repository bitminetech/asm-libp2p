import Proofs.StreamResetRISCV64Transfer
noncomputable section
namespace Libp2p.StreamReset.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


def readHead (c : Call) (t : Machine) (x : Address) := advanceRegister c.base 6 t .x5 x
def checkHead (c : Call) := [event c.base 6 (some (c.record+88,8)),event c.base 7,event c.base 8]

theorem test (e : Boundary c p s) {xs : List Node} (d : ReadyAt c p s t xs) :
    let m := advanceRegister c.base 7 (readHead c t (head xs)) .x6 (-1)
    Recorded c (event c.base 6 (some (c.record+88,8))) t (readHead c t (head xs)) ∧
      Recorded c (event c.base 7) (readHead c t (head xs)) m ∧ Live c p s m 8 ∧
      m.regs.get? .x5 = some (head xs) ∧ m.regs.get? .x6 = some (-1) := by
  let m := readHead c t (head xs)
  obtain ⟨h3,l4⟩ := d.live.load (j := 7) (ptr := c.record) (a := c.record+88) (word := head xs) e
    (.Regidx 12) (.Regidx 5) 88 .x5 id rfl ⟨rfl,.inr (fieldWrite e 88 rfl (by decide))⟩
    (fieldAlign e 88 rfl) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans d.stream)) d.atHead.2.1 put5 rfl (by decide) rfl
  have ex := Observed.RISCV64.execute_addi (prepared c.base 7 m) _ (.Regidx 0) (.Regidx 6) (-1) 0 rfl (put6 _ _)
  obtain ⟨h7,l8⟩ := l4.writeReg (j:=8) e .x6 (-1) rfl (by decide) rfl ex
  have x : m.regs.get? .x5 = some (head xs) := advance_known _ _ _ _ _ (by decide)
  refine ⟨h3.recorded ?_,h7.recorded rfl,l8,(advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans x,
    advance_known _ _ _ _ _ (by decide)⟩
  change event c.base 6 ((t.regs.get? .x12).map (fun x => (x + 88#64,8))) = _
  rw [d.stream]; rfl

theorem empty (e : Boundary c p s) (d : ReadyAt c p s t []) :
    ∃ u, Segment c.base c.caller t (checkHead c) u ∧ Live c p s u 18 ∧
      u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x12 = some c.record ∧ u.regs.get? .x5 = some (-1) ∧ u.mem = t.mem := by
  obtain ⟨r,y,l,x,v⟩ := test e d
  have a := branch8 e l x v
  simp only [if_pos (by rfl : head [] = -1)] at a
  obtain ⟨br,n⟩ := l.taken (j:=18) e a
  refine ⟨_,r (y (br.recorded (data:=none) rfl (.done _))),n,?_,?_,?_,rfl⟩
  all_goals rw [redirected _ _ _ _ _ (by decide) (by decide)]
  · rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),readHead,
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact d.stack
  · rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),readHead,
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact d.stream
  exact x

theorem nonempty (e : Boundary c p s) {h : Node} {xs : List Node} (d : ReadyAt c p s t (h::xs)) :
    ∃ u, Segment c.base c.caller t (checkHead c) u ∧ Live c p s u 9 ∧
      u.regs.get? .x10 = some c.state ∧ u.regs.get? .x2 = some c.frame ∧
      u.regs.get? .x12 = some c.record ∧ u.regs.get? .x5 = some h.offset ∧ u.mem = t.mem := by
  obtain ⟨r,y,l,x,v⟩ := test e d
  have a := branch8 e l x v
  have nz : head (h::xs) ≠ -1 := (d.atHead.1 h List.mem_cons_self).notEnd
  simp only [if_neg nz] at a
  obtain ⟨br,n⟩ := l.fall (j:=9) e rfl a
  refine ⟨_,r (y (br.recorded (data:=none) rfl (.done _))),n,?_,?_,?_,?_,rfl⟩
  all_goals rw [proceeded _ _ _ _ (by decide) (by decide)]
  · rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),readHead,advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]; exact d.state
  · rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),readHead,advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]; exact d.stack
  · rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),readHead,advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]; exact d.stream
  exact x

end Libp2p.StreamReset.RISCV64
