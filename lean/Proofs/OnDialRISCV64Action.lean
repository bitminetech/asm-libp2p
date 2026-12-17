import Proofs.OnDialRISCV64Resume
noncomputable section
namespace Libp2p.OnDial.RISCV64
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



theorem actionW (e : Boundary c p s) (j : Nat) (align : j%8 = 0) (fit : j+8 ≤ room c.q) :
    c.writable (c.dest+word j) := by
  obtain ⟨size,_,al⟩ := actionBounds e.valid
  unfold room at fit
  refine .inr (.inr ⟨c.q.count+24+j,by omega,by omega,?_⟩)
  simp [Call.dest,cursor,word,BitVec.ofNat_add,BitVec.add_assoc]

theorem startW (e : Boundary c p s) (fit : 8 ≤ room c.q) : c.writable c.dest := by
  simpa [word] using actionW e 0 (by decide) (by omega)

theorem countW (e : Boundary c p s) : c.writable (c.actions+16) := by
  have := (actionBounds e.valid).1
  exact .inr (.inr ⟨16,by decide,by omega,rfl⟩)

theorem emit (e : Boundary c p s) (h : Delta p c.rest (spills c p s) t)
    (j : Nat) (align : j%8 = 0) (fit : j+8 ≤ room c.q) (v : Word) :
    Delta p c.rest (spills c p s) (storeWord p t (c.dest+word j) v) := by
  refine Delta.set e h (actionW e j align fit) ?_ v
  intro x hx
  have := (actionBounds e.valid).1
  unfold room at fit
  have eq : c.dest+word j = c.actions+word (c.q.count+24+j) := by
    simp [Call.dest,cursor,word,BitVec.ofNat_add,BitVec.add_assoc]
  rw [eq] at hx
  exact .inr (.inr (.inr (actionPart e (by omega) hx)))

theorem emitCount (e : Boundary c p s) (h : Delta p c.rest (spills c p s) t) (v : Word) :
    Delta p c.rest (spills c p s) (storeWord p t (c.actions+16) v) := by
  have := (actionBounds e.valid).1
  exact Delta.set e h (countW e) (fun _ a => .inr (.inr (.inr (actionPart e (i:=16) (by omega) a)))) _

theorem failedSafe (e : Boundary c p s) (h : Delta p c.rest (spills c p s) t)
    (fit : 32 ≤ room c.q) : Delta p c.rest (spills c p s) (failed (storeWord p) c.actions c.q t) := by
  have d0 := emit e h 0 (by decide) (by omega) 32
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at d0
  have d1 := emit e d0 8 (by decide) (by omega) (9)
  have d2 := emit e d1 16 (by decide) (by omega) (c.q.token)
  have d3 := emit e d2 24 (by decide) (by omega) (4)
  exact emitCount e d3 (word c.q.count+32)

theorem dialSafe (e : Boundary c p s) (h : Delta p c.rest (spills c p s) t)
    (fit : 56 ≤ room c.q) : Delta p c.rest (spills c p s) (dial (storeWord p) c.actions c.q t) := by
  have d0 := emit e h 0 (by decide) (by omega) 56
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at d0
  have d1 := emit e d0 8 (by decide) (by omega) (1)
  have d2 := emit e d1 16 (by decide) (by omega) (handle c.q)
  have d3 := emit e d2 24 (by decide) (by omega) (c.q.addr0)
  have d4 := emit e d3 32 (by decide) (by omega) (c.q.addr1)
  have d5 := emit e d4 40 (by decide) (by omega) (c.q.addr2)
  have d6 := emit e d5 48 (by decide) (by omega) (c.q.addr3)
  exact emitCount e d6 (word c.q.count+56)

end Libp2p.OnDial.RISCV64
