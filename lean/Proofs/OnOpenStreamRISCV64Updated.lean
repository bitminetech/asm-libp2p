import Proofs.OnOpenStreamRISCV64Write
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

theorem updated (e : Boundary c p s) (fit : Fits (action c.q))
    (offset : loadWord p (notice c p m) (c.actions+8) = word c.q.offset) :
    loadWord p (reserved c p m) (c.actions+8) = word c.q.offset ∧
    loadWord p (reserved c p m) (c.actions+16) = word (c.q.used+32) := by
  let n := storeWord p (notice c p m) (c.actions+16) (word (c.q.used+32))
  have a : loadWord p n (c.actions+8) = word c.q.offset := by
    refine Eq.trans ?_ offset
    apply preserved e (actionHeader e 16 (by decide) (by decide))
      (fun _ a => .inr (.inr (.inl (actionPart e (i:=8) (by have := actionBound e; omega) a))))
    rintro _ ⟨⟨k,hk⟩,rfl⟩ ⟨⟨l,hl⟩,eq⟩
    bv_omega
  have b := latest e (notice c p m) (actionHeader e 16 (by decide) (by decide)) (word (c.q.used+32))
  have eq : reserved c p m = (storeWord p (storeWord p (storeWord p (storeWord p n (dest c.actions (action c.q)) 32) (dest c.actions (action c.q)+8) 12) (dest c.actions (action c.q)+16) 0) (dest c.actions (action c.q)+24) 0) := by
    unfold reserved ActionReserve.RISCV64.expected ActionReserve.appendRecord ShellEvent.appendRecord
    rw [if_pos fit]
    unfold ShellEvent.newCount
    rw [if_pos fit]
    rfl
  rw [eq]
  constructor
  · have h0 : loadWord p n (c.actions+8) = word c.q.offset := a
    have h1 := (headerKeep e fit n 8 (by decide) 0 (by decide) (by decide) 32).trans h0
    have h2 := (headerKeep e fit (storeWord p n (dest c.actions (action c.q)+word 0) 32) 8 (by decide) 8 (by decide) (by decide) 12).trans h1
    have h3 := (headerKeep e fit (storeWord p (storeWord p n (dest c.actions (action c.q)+word 0) 32) (dest c.actions (action c.q)+word 8) 12) 8 (by decide) 16 (by decide) (by decide) 0).trans h2
    have h4 := (headerKeep e fit (storeWord p (storeWord p (storeWord p n (dest c.actions (action c.q)+word 0) 32) (dest c.actions (action c.q)+word 8) 12) (dest c.actions (action c.q)+word 16) 0) 8 (by decide) 24 (by decide) (by decide) 0).trans h3
    rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at h4
    exact h4
  · have h0 : loadWord p n (c.actions+16) = word (c.q.used+32) := b
    have h1 := (headerKeep e fit n 16 (by decide) 0 (by decide) (by decide) 32).trans h0
    have h2 := (headerKeep e fit (storeWord p n (dest c.actions (action c.q)+word 0) 32) 16 (by decide) 8 (by decide) (by decide) 12).trans h1
    have h3 := (headerKeep e fit (storeWord p (storeWord p n (dest c.actions (action c.q)+word 0) 32) (dest c.actions (action c.q)+word 8) 12) 16 (by decide) 16 (by decide) (by decide) 0).trans h2
    have h4 := (headerKeep e fit (storeWord p (storeWord p (storeWord p n (dest c.actions (action c.q)+word 0) 32) (dest c.actions (action c.q)+word 8) 12) (dest c.actions (action c.q)+word 16) 0) 16 (by decide) 24 (by decide) (by decide) 0).trans h3
    rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at h4
    exact h4


end Libp2p.OnOpenStream.RISCV64
