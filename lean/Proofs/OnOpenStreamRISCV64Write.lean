import Proofs.OnOpenStreamRISCV64Stages
noncomputable section
namespace Libp2p.OnOpenStream.RISCV64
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


variable {h m : Machine}
open ShellEvent (Fits dest)

theorem actionSpan (_e : Boundary c p s) (fit : Fits (action c.q)) :
    c.q.offset + c.q.used + 32 ≤ c.q.capacity := by
  have f : 32 ≤ c.q.capacity - (c.q.offset+c.q.used) := fit
  omega

theorem actionBound (e : Boundary c p s) : 24 ≤ c.q.capacity := by
  have f : 24 ≤ c.q.offset := e.valid.actions.header
  have g : c.q.offset + c.q.used ≤ c.q.capacity := e.valid.actions.within
  omega

theorem actionHeader (e : Boundary c p s) (i : Nat) (al : i%8=0) (hi : i+8≤24) :
    c.writable (c.actions+word i) :=
  .inr (.inl ⟨i,al,Nat.le_trans hi (actionBound e),rfl⟩)

theorem actionWrite (e : Boundary c p s) (fit : Fits (action c.q))
    (i : Nat) (al : i%8=0) (hi : i+8≤32) :
    c.writable (dest c.actions (action c.q)+word i) := by
  have a : c.q.offset%8=0 := e.valid.actions.aligned
  have b : c.q.used%8=0 := e.valid.actions.whole
  have := actionSpan e fit
  refine .inr (.inl ⟨c.q.offset+c.q.used + i,by omega,by omega,?_⟩)
  unfold dest ShellEvent.Request.cursor action word
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem actionStart (e : Boundary c p s) (fit : Fits (action c.q)) :
    c.writable (dest c.actions (action c.q)) := by
  simpa [word] using actionWrite e fit 0 (by decide) (by decide)

theorem actionPart (e : Boundary c p s) {i : Nat} (h : i+8 ≤ c.q.capacity) {x : Address}
    (ha : AtByte (c.actions+word i) 8 x) : c.actionMem.Contains x := by
  obtain ⟨⟨j,hj⟩,rfl⟩ := ha
  unfold word
  rw [address_offset]
  exact region_contains_offset _ e.actionValid _ (show i+j < c.q.capacity by omega)

theorem payload (e : Boundary c p s) (fit : Fits (action c.q)) (i : Nat) (hi : i+8 ≤ 32)
    {x : Address} (ha : AtByte (dest c.actions (action c.q)+word i) 8 x) :
    c.actionMem.Contains x := by
  have := actionSpan e fit
  apply actionPart e (i:=c.q.offset+c.q.used + i) (by omega)
  unfold dest ShellEvent.Request.cursor action word at ha
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at ha
  exact ha

theorem firstPayload (e : Boundary c p s) (fit : Fits (action c.q)) {x : Address}
    (ha : AtByte (dest c.actions (action c.q)) 8 x) : c.actionMem.Contains x := by
  apply payload e fit 0 (by decide)
  simpa [word] using ha

theorem headerKeep (e : Boundary c p s) (fit : Fits (action c.q)) (m : Machine)
    (i : Nat) (hi : i+8≤24) (j : Nat) (hj : j+8≤32) (al : j%8=0) (v : Word) :
    loadWord p (storeWord p m (dest c.actions (action c.q)+word j) v) (c.actions+word i) =
      loadWord p m (c.actions+word i) := by
  apply preserved e (actionWrite e fit j al hj)
    (fun _ a => .inr (.inr (.inl (actionPart e (Nat.le_trans hi (actionBound e)) a))))
  rintro _ ⟨⟨k,hk⟩,rfl⟩ ⟨⟨l,hl⟩,eq⟩
  have a : 24 ≤ c.q.offset := e.valid.actions.header
  have b := actionSpan e fit
  have d : c.q.capacity < 2^64 := e.valid.actions.sizeFits
  change c.actions + word i + word k = c.actions + word (c.q.offset+c.q.used) + word j + word l at eq
  unfold word at eq; bv_omega


end Libp2p.OnOpenStream.RISCV64
