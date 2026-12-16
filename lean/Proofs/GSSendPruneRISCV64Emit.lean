import Proofs.GSSendPruneRISCV64Outer
import Proofs.GSSendPruneRISCV64Inner
noncomputable section
namespace Libp2p.GSSendPrune.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open GSRpc (writes emit)
open MsPut.RISCV64 (writeByte)

theorem outerEmit (e : Boundary c p s) (nz : place c.q ≠ 0)
    {a w : Word} {m : Machine} {xs : List Byte} (enc : GSRpc.Encoding w xs)
    (h : Writing c p s t 36 a w m) (can : ∀ j < xs.length, c.payload (a+word j)) :
    ∃ u y, Segment c.base c.caller t (writes (outerMore c) (outerLast c) a xs.length) u ∧
      Writing c p s u 44 (a+word xs.length) y (emit (writeByte p) a m xs) := by
  induction enc generalizing t a m with
  | last w small =>
    have first : c.payload a := by simpa [word,GSRpc.word,GSAlloc.word] using can 0 (by simp)
    obtain ⟨u,path,done⟩ := outerLastRun e nz h first small
    exact ⟨u,w,path,done⟩
  | more w large enc ih =>
    rename_i tail
    have first : c.payload a := by simpa [word,GSRpc.word,GSAlloc.word] using can 0 (by simp)
    obtain ⟨u,path,next⟩ := outerMoreRun e nz h first large
    have rest : ∀ j < tail.length, c.payload (a+1+word j) := by
      intro j hj
      simpa [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc] using can (1 + j) (by simp; omega)
    obtain ⟨v,y,finish,done⟩ := ih next rest
    refine ⟨v,y,?_,?_⟩
    · have ne := enc.ne
      cases tail with
      | nil => contradiction
      | cons => exact path.append finish
    · rw [List.length_cons,Nat.add_comm tail.length,show word (1 + tail.length) =
        1 + word tail.length from BitVec.ofNat_add ..,← BitVec.add_assoc]
      exact done

theorem innerEmit (e : Boundary c p s) (nz : place c.q ≠ 0)
    {a w : Word} {m : Machine} {xs : List Byte} (enc : GSRpc.Encoding w xs)
    (h : Writing c p s t 50 a w m) (can : ∀ j < xs.length, c.payload (a+word j)) :
    ∃ u y, Segment c.base c.caller t (writes (innerMore c) (innerLast c) a xs.length) u ∧
      Writing c p s u 58 (a+word xs.length) y (emit (writeByte p) a m xs) := by
  induction enc generalizing t a m with
  | last w small =>
    have first : c.payload a := by simpa [word,GSRpc.word,GSAlloc.word] using can 0 (by simp)
    obtain ⟨u,path,done⟩ := innerLastRun e nz h first small
    exact ⟨u,w,path,done⟩
  | more w large enc ih =>
    rename_i tail
    have first : c.payload a := by simpa [word,GSRpc.word,GSAlloc.word] using can 0 (by simp)
    obtain ⟨u,path,next⟩ := innerMoreRun e nz h first large
    have rest : ∀ j < tail.length, c.payload (a+1+word j) := by
      intro j hj
      simpa [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc] using can (1 + j) (by simp; omega)
    obtain ⟨v,y,finish,done⟩ := ih next rest
    refine ⟨v,y,?_,?_⟩
    · have ne := enc.ne
      cases tail with
      | nil => contradiction
      | cons => exact path.append finish
    · rw [List.length_cons,Nat.add_comm tail.length,show word (1 + tail.length) =
        1 + word tail.length from BitVec.ofNat_add ..,← BitVec.add_assoc]
      exact done

end Libp2p.GSSendPrune.RISCV64
