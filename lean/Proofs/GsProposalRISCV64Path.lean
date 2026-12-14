import Proofs.GsProposalRISCV64Memory

noncomputable section
namespace Libp2p.GsProposal.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (address_offset patchWord)

variable (p : Placement) (c : Call) (s : Machine)

def count : Word := v12 p s c + v13 p s c
def difference : Word := count p c s - index p s c
def comparison : Word := if (count p c s).toNat < (index p s c).toNat then 1 else 0
def mask : Word := comparison p c s + (-1 : Word)
def rowWord : Word := difference p c s &&& mask p c s
def scaled : Word := rowWord p c s <<< (4 : Nat)
def tableAddress : Word := c.base + 30 + 34
def wordAddress : Word := tableAddress c + scaled p c s
def lo : Word := mappedBytes (p.view s) (wordAddress p c s) 8
def hi : Word := mappedBytes (p.view s) (wordAddress p c s + 8) 8

theorem selected_address (e : Entry p c s) :
    wordAddress p c s = literal c (selected p s c) := by
  unfold wordAddress tableAddress scaled rowWord difference mask comparison count
  rw [clamped _ _ _ e.valid]
  change c.base + 30 + 34 + (BitVec.ofNat 64 (row (selected p s c)) <<< (4 : Nat)) = _
  generalize selected p s c = v
  cases v <;> simp only [literal, literalOffset, row, BitVec.add_assoc] <;> rfl

theorem selected_lo (e : Entry p c s) :
    lo p c s = (proposal (selected p s c)).1 := by
  rw [lo, selected_address p c s e]
  exact (e.literals _).1

theorem selected_hi (e : Entry p c s) :
    hi p c s = (proposal (selected p s c)).2 := by
  rw [hi, selected_address p c s e]
  exact (e.literals _).2

def state1 : Machine := writeAdvanced c 0 s .x5 (v12 p s c)
def state2 : Machine := writeAdvanced c 1 (state1 p c s) .x6 (v13 p s c)
def state3 : Machine := writeAdvanced c 2 (state2 p c s) .x7 (index p s c)
def state4 : Machine := writeAdvanced c 3 (state3 p c s) .x5 (count p c s)
def state5 : Machine := writeAdvanced c 4 (state4 p c s) .x6 (comparison p c s)
def state6 : Machine := writeAdvanced c 5 (state5 p c s) .x6 (mask p c s)
def state7 : Machine := writeAdvanced c 6 (state6 p c s) .x5 (difference p c s)
def state8 : Machine := writeAdvanced c 7 (state7 p c s) .x5 (rowWord p c s)
def state9 : Machine := writeAdvanced c 8 (state8 p c s) .x5 (scaled p c s)
def state10 : Machine := writeAdvanced c 9 (state9 p c s) .x6 (c.base + 30)
def state11 : Machine := writeAdvanced c 10 (state10 p c s) .x6 (tableAddress c)
def state12 : Machine := writeAdvanced c 11 (state11 p c s) .x6 (wordAddress p c s)
def state13 : Machine := writeAdvanced c 12 (state12 p c s) .x7 (lo p c s)
def state14 : Machine := writeAdvanced c 13 (state13 p c s) .x28 (hi p c s)
def state15 : Machine := stored p c 14 (state14 p c s) c.output (lo p c s)
def state16 : Machine := stored p c 15 (state15 p c s) (c.output + 8) (hi p c s)
def state17 : Machine := writeAdvanced c 16 (state16 p c s) .x10 (0)
def state18 : Machine := jumpAdvanced c 17 (state17 p c s)

private theorem stable_written {p c s t} (stable : Stable p s t)
    (i : Fin 18) (r : Register) (v : RegisterType r) (reg : volatile r = true) :
    Stable p s (writeAdvanced c i t r v) :=
  ((stable.put .nextPC _ rfl).put r v reg).put .PC _ rfl

private theorem stable_stored {p c s t} (e : Entry p c s) (stable : Stable p s t)
    (i : Fin 18) (a : Address) (allowed : dataWrites c a) (value : Word) :
    Stable p s (stored p c i t a value) :=
  (patch_stable e (stable.put .nextPC _ rfl) allowed value).put .PC _ rfl

private theorem stable_return {p c s t} (stable : Stable p s t) :
    Stable p s (jumpAdvanced c 17 t) :=
  ((stable.put .nextPC _ rfl).put .nextPC _ rfl).put .PC _ rfl

theorem stable_path (e : Entry p c s) :
    Stable p s (state1 p c s) ∧
    Stable p s (state2 p c s) ∧
    Stable p s (state3 p c s) ∧
    Stable p s (state4 p c s) ∧
    Stable p s (state5 p c s) ∧
    Stable p s (state6 p c s) ∧
    Stable p s (state7 p c s) ∧
    Stable p s (state8 p c s) ∧
    Stable p s (state9 p c s) ∧
    Stable p s (state10 p c s) ∧
    Stable p s (state11 p c s) ∧
    Stable p s (state12 p c s) ∧
    Stable p s (state13 p c s) ∧
    Stable p s (state14 p c s) ∧
    Stable p s (state15 p c s) ∧
    Stable p s (state16 p c s) ∧
    Stable p s (state17 p c s) ∧
    Stable p s (state18 p c s) := by
  have z := Stable.refl p s
  have h1 : Stable p s (state1 p c s) := stable_written z 0 .x5 (v12 p s c) rfl
  have h2 : Stable p s (state2 p c s) := stable_written h1 1 .x6 (v13 p s c) rfl
  have h3 : Stable p s (state3 p c s) := stable_written h2 2 .x7 (index p s c) rfl
  have h4 : Stable p s (state4 p c s) := stable_written h3 3 .x5 (count p c s) rfl
  have h5 : Stable p s (state5 p c s) := stable_written h4 4 .x6 (comparison p c s) rfl
  have h6 : Stable p s (state6 p c s) := stable_written h5 5 .x6 (mask p c s) rfl
  have h7 : Stable p s (state7 p c s) := stable_written h6 6 .x5 (difference p c s) rfl
  have h8 : Stable p s (state8 p c s) := stable_written h7 7 .x5 (rowWord p c s) rfl
  have h9 : Stable p s (state9 p c s) := stable_written h8 8 .x5 (scaled p c s) rfl
  have h10 : Stable p s (state10 p c s) := stable_written h9 9 .x6 (c.base + 30) rfl
  have h11 : Stable p s (state11 p c s) := stable_written h10 10 .x6 (tableAddress c) rfl
  have h12 : Stable p s (state12 p c s) := stable_written h11 11 .x6 (wordAddress p c s) rfl
  have h13 : Stable p s (state13 p c s) := stable_written h12 12 .x7 (lo p c s) rfl
  have h14 : Stable p s (state14 p c s) := stable_written h13 13 .x28 (hi p c s) rfl
  have h15 : Stable p s (state15 p c s) := stable_stored e h14 14 c.output (.inl rfl) (lo p c s)
  have h16 : Stable p s (state16 p c s) := stable_stored e h15 15 (c.output + 8) (.inr rfl) (hi p c s)
  have h17 : Stable p s (state17 p c s) := stable_written h16 16 .x10 (0) rfl
  have h18 : Stable p s (state18 p c s) := stable_return h17
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩

theorem final_regs (e : Entry p c s) : Kept s (state18 p c s) :=
  (stable_path p c s e).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem final_pc : (state18 p c s).regs.get? .PC = some c.stop := read_put _ _ _

theorem final_status : (state18 p c s).regs.get? .x10 = some 0 := by
  unfold state18 jumpAdvanced
  rw [read_put_other _ _ _ _ (by decide : .x10 ≠ .PC),
    read_put_other _ _ _ _ (by decide : .x10 ≠ .nextPC)]
  unfold prepared
  rw [read_put_other _ _ _ _ (by decide : .x10 ≠ .nextPC)]
  unfold state17 writeAdvanced
  rw [read_put_other _ _ _ _ (by decide : .x10 ≠ .PC)]
  exact read_put _ _ _

theorem final_memory (e : Entry p c s) :
    (state18 p c s).mem = referenceMemory p s c := by
  change (patchWord (patchWord s (p.physical c.output) (lo p c s))
    (p.physical (c.output + 8)) (hi p c s)).mem = _
  rw [selected_lo p c s e, selected_hi p c s e]
  rfl

end Libp2p.GsProposal.RISCV64
