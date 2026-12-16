import Proofs.GSSendPartialRISCV64Measure
import Proofs.GSSendPartialSpan
import Proofs.GSSendPartialRISCV64Check
noncomputable section
namespace Libp2p.GSSendPartial.RISCV64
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



theorem targetOwned (e : Boundary c p s) (nz : place c.q ≠ 0) (x : Word) (h : c.payload x) :
    c.owned x := .inl (payloadPart e nz h)


theorem fieldAllocated (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    (d : Delta p c.payload (allocated c p s) t) {a : Word} (slot : FieldSlot c.input a) :
    loadWord p t a = loadWord p s a := by
  obtain ⟨i,lo,hi,al,rfl⟩ := slot
  have arg (x : Word) (h : SeenFind.AtByte (c.input+word i) 8 x) := argPart e hi h
  have own (x : Word) (h : SeenFind.AtByte (c.input+word i) 8 x) : c.owned x := .inr (.inr (arg x h))
  refine (Delta.read e d (targetOwned e nz) own
    (fun x h w => e.distinct x (.inl (payloadPart e nz w)) (arg x h))).trans ?_
  refine (carry e z.delta (fun _ w => .inr (.inl w)) own ?_).trans ?_
  · rintro x ⟨⟨j,hj⟩,rfl⟩ w
    apply e.descriptorSeparate _ w (i+j) (by omega) (by omega)
    simp [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc]
  refine (Delta.read e (editsDelta e) (fun x h => .inr (.inr (prepOwned e x h))) own ?_).trans
    (fieldSpilled e ⟨i,lo,hi,al,rfl⟩)
  rintro x h (j|j)
  · exact slotApart (p:=c.input) (j:=16) hi (by decide) (by omega) h j
  exact slotApart (p:=c.input) (j:=24) hi (by decide) (by omega) h j

theorem contentRead (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    (d : Delta p c.payload (allocated c p s) t) :
    Content (p.view t).byteAt c.eventPtr c.q := by
  intro f hf i hi
  exact (((z.full e).chain d (fun x hx => .inl (targetOwned e nz x hx))).view
    (e.eventSeparate _ ⟨f,hf,i,hi,rfl⟩)).trans (e.content f hf i hi)

end Libp2p.GSSendPartial.RISCV64
