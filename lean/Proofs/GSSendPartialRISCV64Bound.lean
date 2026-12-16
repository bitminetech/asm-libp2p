import Proofs.GSSendPartialSlices
import Proofs.GSSendPartialRISCV64Fill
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


open GSRpc (stepsBound writesBound code codeLimit)

theorem copyBound (c : Call) (a p : Word) (n : Nat) : (copies c a p n).length ≤ 8*n+2 := by
  induction n generalizing a p with
  | zero => simp [copies,copyDone]
  | succ n ih =>
    rw [copies,List.length_append]
    have := ih (a+1) (p+1)
    simp only [copyByte,List.length_cons,List.length_nil]
    omega

theorem measureBound (c : Call) (d : Word) (fs : List Part) :
    (measure c d fs).length ≤ 50*fs.length + 3 := by
  induction fs generalizing d with
  | nil => simp [measure,sizeKey]
  | cons f fs ih =>
    have tick := stepsBound (outerRound c) (by simp [outerRound]) (code f.size).length
    have next := ih (d+24)
    have len := codeLimit f.size
    rw [measure]
    simp only [sizeKey,lengthStart,sizeNext,List.length_cons,List.length_append,List.length_nil]
    omega

theorem partsBound (c : Call) (src d x : Word) (fs : List Part) :
    (emitParts c src d x fs).length ≤ 110*fs.length + 3 + 8*(pack fs).length := by
  induction fs generalizing d x with
  | nil => simp [emitParts,readKey,pack]
  | cons f fs ih =>
    have tick := writesBound (outerMore c) (outerLast c) (by intro; simp [outerMore])
      (by intro; simp [outerLast]) (x+1) (code f.size).length
    have len := codeLimit f.size
    have cp := copyBound c (src+f.offset) (x+1+word (code f.size).length) f.bytes.length
    have next := ih (d+24) (x+word f.encode.length)
    have bytes : f.bytes.length ≤ f.encode.length := by
      rw [encodeEq,wirePart,List.length_cons,List.length_append]
      omega
    rw [emitParts,pack_cons]
    simp only [readKey,writeKey,threshold,prepareCopy,writeNext,List.length_cons,List.length_append,List.length_nil]
    omega

theorem bound (v : Valid c.q) (run : Run c p s t) : (events c).length ≤ 9000 + 8*(GSSendPartial.payload c.q).length := by
  have cnt := partCount v
  have ms := measureBound c c.input c.q.parts
  have ps := partsBound c c.eventPtr c.input c.origin c.q.parts
  change _ ≤ 9000 + 8*(pack c.q.parts).length
  obtain ⟨_,m,_⟩ := run
  unfold events
  unfold Body at m
  obtain ⟨_,_,_,_,entry,_,_,rest⟩ := m
  have first := GSRpc.RISCV64.bound entry
  by_cases skip : place c.q = 0 <;> simp only [Dispatch,skip,↓reduceIte] at rest ⊢
  · simp only [before,initial,reservePhase,checkPhase,exitPhase,List.length_append,List.length_cons,List.length_nil]
    omega
  obtain ⟨_,_,_,call⟩ := rest
  have last := GSPush.RISCV64.bound call
  simp only [before,initial,reservePhase,checkPhase,fillPhase,prepareWrite,queuePhase,exitPhase,List.length_append,List.length_cons,List.length_nil]
  omega


end Libp2p.GSSendPartial.RISCV64
