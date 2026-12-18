import Proofs.MplexEmitDecimal
import Proofs.MplexEmitRISCV64Digit
import Proofs.MplexEmitRISCV64Branch
noncomputable section
namespace Libp2p.MplexEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte)
open MsPut.RISCV64 (writeByte)
open IdxFind.RISCV64 (reg28 put28 reg29 put29 reg30 put30 reg31 put31)
variable {m n : Machine} {rs : List Record} {z : Spot}


def DigitsInv (c : Call) (p : Mapping) (s : Machine) (g : Cursor) (m : Machine) (done : Bool) (j : Nat) (v : Word) (t : Machine) :=
  Frame c p s t ∧ Agree p c.scratch m t ∧ atDigit c g done j v t

def digitAt (c : Call) (p : Mapping) (t : Machine) (j : Nat) :=
  (p.view t).byteAt (c.frame+112+word j)

def DigitsRun (c : Call) (g : Cursor) (a : Word) (i k : Nat) (t u : Machine) :=
  Segment c.base c.caller t (walk (fun r v => block c.base c.state c.frame c.request c.actions c.receipt c.q g r v [44, 45, 46, 47, 48, 49, 50, 51]) a (c.frame+112+word i) false k) u

private theorem nextDigit (e : Boundary c p s) (g : Cursor) (m : Machine)
    (a : Word) (j : Nat) (v : Word) (t : Machine) (bound : j < 20)
    (before : DigitsInv c p s g m false j v t) :
    ∃ y, DigitsRun c g a j 1 t y ∧
      DigitsInv c p s g m (decide (v/10 = 0)) (j+1) (v/10) y ∧
      digitAt c p y j = decimal v ∧ ∀ l < j, digitAt c p y l = digitAt c p t l := by
  obtain ⟨st,agree,ctrl⟩ := before
  obtain ⟨y,run,ym,sy,post⟩ := digitStep e g a j v bound st ctrl
  have localD : c.scratch (c.frame+112+word j) := .inl (digitLocal e j bound)
  have upd : Delta p c.scratch t (writeByte p t (c.frame+112+word j) (decimal v)) :=
    ChunkTake.RISCV64.Delta.byte (ChunkTake.RISCV64.Delta.refl _ _ _) localD _
  have dg : Delta p c.scratch t y := upd.same ym
  unfold digitAt
  refine ⟨y,?_,⟨sy,?_,post⟩,?_,?_⟩
  · unfold DigitsRun
    simp only [walk,List.append_nil]
    exact run
  · exact agree.chain dg
  · change y.mem[(p.physical (c.frame+112+word j)).toNat]?.getD 0 = _
    rw [ym]
    simp [writeByte,VarintLength.RISCV64.patchByte,Std.ExtHashMap.getElem?_insert]
  · intro l lt
    have d : Delta p (fun a => a = c.frame+112+word j) t y :=
      Delta.same (ChunkTake.RISCV64.Delta.byte (ChunkTake.RISCV64.Delta.refl p (fun a => a = c.frame+112+word j) t) (a:=c.frame+112+word j) rfl (decimal v)) ym
    apply d.view
    rintro _ rfl eq
    exact byteOffset (c.frame+112) lt (by omega) (e.injective _ _
      (.inl (digitLocal e l (by omega))) (.inl (digitLocal e j bound)) eq)

theorem makeName (e : Boundary c p s) (g : Cursor) (m : Machine)
    (start : DigitsInv c p s g m false 0 c.q.id t) :
    ∃ y, Segment c.base c.caller t (decimalTrace (block c.base c.state c.frame c.request c.actions c.receipt c.q g) (c.frame) (name c.q).length) y ∧
      DigitsInv c p s g m true (name c.q).length 0 y ∧ named c p y := by
  have join : ∀ a j k t u w, DigitsRun c g a j 1 t u →
      DigitsRun c g (a+1) (j+1) k u w → DigitsRun c g a j (k+1) t w := by
    intro a j k t u w one tail
    unfold DigitsRun at *
    simp only [walk,List.append_nil] at one
    rw [walk]
    rw [show c.frame+112+word (j+1) = c.frame+112+word j+1 by
      simp [word,BitVec.ofNat_add,BitVec.add_assoc]] at tail
    exact one.append tail
  obtain ⟨y,run,post,values,_⟩ := decimalRun (DigitsInv c p s g m) (digitAt c p) (DigitsRun c g)
    (nextDigit e g m) join 19 0 0 c.q.id t (by decide) (tenRange _) start
  refine ⟨y,?_,?_,?_⟩
  · simpa only [DigitsRun,decimalTrace,name,List.length_reverse,show word 0 = 0#64 by rfl,BitVec.add_zero] using run
  · simpa only [name,List.length_reverse,Nat.zero_add] using post
  · simpa only [named,digitAt,Nat.zero_add] using values

end Libp2p.MplexEmit.RISCV64
