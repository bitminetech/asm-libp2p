import Proofs.YamuxStreamRISCV64Rows
noncomputable section
namespace Libp2p.YamuxStream.RISCV64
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


variable {P : Address → Prop}

theorem Delta.both (h : Delta p P t u) (a v : Word) :
    Delta p P (storeWord p t a v) (storeWord p u a v) := by
  intro y hy
  have range : List.range 8 = [0,1,2,3,4,5,6,7] := rfl
  simp only [storeWord,patchWord,range,List.foldl_cons,List.foldl_nil,
    VarintLength.RISCV64.patchByte,Std.ExtHashMap.getElem?_insert,h y hy]

theorem Delta.short (h : Delta p P t u) (a : Word) (v : BitVec 32) :
    Delta p P (storeShort p t a v) (storeShort p u a v) := by
  intro y hy
  have range : List.range 4 = [0,1,2,3] := rfl
  simp only [storeShort,MuxRst.RISCV64.patchU32,range,List.foldl_cons,List.foldl_nil,
    VarintLength.RISCV64.patchByte,Std.ExtHashMap.getElem?_insert,h y hy]

theorem Delta.clear (h : Delta p P t u) (a : Word) (k : Nat) :
    Delta p P (AllocSlot.clear (storeWord p) a t k) (AllocSlot.clear (storeWord p) a u k) := by
  induction k generalizing a t u with
  | zero => exact h
  | succ n ih => exact ih (h.both _ _) _

def temp (c : Call) (a : Word) := c.scratch a ∨ AtByte c.actions 8 a

theorem publish (e : Boundary c p s) (h : Delta p (temp c) t u) (v : Word) :
    Delta p c.scratch (storeWord p t c.actions v) (storeWord p u c.actions v) := by
  intro y hy
  by_cases wr : ∃ j < 8, y = p.physical c.actions + word j
  · obtain ⟨j,hj,rfl⟩ := wr
    exact (VarintLength.RISCV64.patchWord_byte u _ v j hj).trans
      (VarintLength.RISCV64.patchWord_byte t _ v j hj).symm
  apply h.both
  rintro x (g|⟨⟨j,hj⟩,rfl⟩)
  · exact hy x g
  · exact fun eq => wr ⟨j,hj,eq.trans (e.contiguous _ (outputW c) j hj)⟩

theorem reserveSame (e : Boundary c p s) (h : Delta p (temp c) t u) (r : AllocSlot.Request) :
    Delta p c.scratch (AllocSlot.reference (storeWord p) c.state c.actions r t)
      (AllocSlot.reference (storeWord p) c.state c.actions r u) := by
  unfold AllocSlot.reference
  split
  · exact publish e h _
  · exact publish e ((h.both _ _).clear _ _) _

theorem streamSame (e : Boundary c p s) (h : Delta p (temp c) t u) (r : StreamNew.Request) :
    Delta p c.scratch (StreamNew.reference (storeWord p) c.state c.actions r t)
      (StreamNew.reference (storeWord p) c.state c.actions r u) := by
  have eq := reserveSame e h r.table
  unfold StreamNew.reference
  split
  · exact eq
  · unfold StreamNew.link StreamNew.populate
    simp only
    split
    · iterate 12 apply Delta.both
      exact eq
    · iterate 13 apply Delta.both
      exact eq

theorem Delta.enqueueBoth (h : Delta p P t u) (a : Word) (r : Request) :
    Delta p P (enqueue (storeWord p) (storeShort p) a r t) (enqueue (storeWord p) (storeShort p) a r u) := by
  unfold enqueue
  split
  · exact (h.short _ _).both _ _
  · exact h

theorem queryTemp (e : Boundary c p s) : Delta p (temp c) s (preparedQuery c p s) :=
  (queryChange e).widen (fun _ g => .inl (.inl g))

theorem foundTemp (e : Boundary c p s) : Delta p (temp c) s (found c p s) :=
  Delta.set e (queryTemp e) (outputW c) (fun _ g => .inr g) _

theorem switchTemp (e : Boundary c p s) : Delta p (temp c) s (switched c p s) := by
  apply Delta.set e _ (ok56 c) (fun _ g => .inl (.inl (framePart e (i:=56) (by decide) g)))
  exact foundTemp e

theorem createTemp (e : Boundary c p s) : Delta p (temp c) s (creating c p s) := by
  apply Delta.set e _ (ok40 c) (fun _ g => .inl (.inl (framePart e (i:=40) (by decide) g)))
  apply Delta.set e _ (ok72 c) (fun _ g => .inl (.inl (framePart e (i:=72) (by decide) g)))
  exact foundTemp e

end Libp2p.YamuxStream.RISCV64
