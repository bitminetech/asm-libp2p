import Proofs.GSRpcRISCV64Emit
import Proofs.GSRpcRISCV64Key
import Proofs.GSRpcRISCV64Check
noncomputable section
namespace Libp2p.GSRpc.RISCV64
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


open MsPut.RISCV64 (writeByte)
private theorem finishOffset (p x a d : Word) :
    p+(x+24)+a+1+d-p = x+24+(a+(1+d)) := by
  simp only [BitVec.add_assoc]
  rw [BitVec.add_comm p,BitVec.add_sub_cancel]


theorem ranges (v : Valid c.q) :
    (∀ i < (code (body c.q)).length, c.payload (c.origin+word i)) ∧ c.payload (keyAt c) ∧
      (∀ i < (code c.q.length).length, c.payload (keyAt c+1+word i)) := by
  have length := congrArg List.length (headerEq v)
  rw [List.length_append,List.length_cons] at length
  refine ⟨fun i hi => ⟨i,by omega,rfl⟩,⟨(code (body c.q)).length,by omega,rfl⟩,?_⟩
  intro i hi
  refine ⟨(code (body c.q)).length + (1 + i),by omega,?_⟩
  simp [address,keyAt,word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc]

theorem writeRun (e : Boundary c p s) (nz : chunk c.q ≠ 0)
    (h : Ready c p s t 19 (chunk c.q) (allocated c p s)) :
    ∃ u, Segment c.base c.caller t (writePhase c) u ∧
      Ready c p s u 47 (place c.q) (encoded c p s) := by
  obtain ⟨outer,key,inner⟩ := ranges (c:=c) e.valid
  obtain ⟨_,p0,h0⟩ := prepareWriteRun e h
  obtain ⟨_,_,p1,h1⟩ := outerEmit e nz (encoding (body c.q)) h0 outer
  have st := emitDelta (Delta.refl p c.heap.Contains (allocated c p s)) c.origin (code (body c.q))
    (fun i hi => payloadPart e nz (outer i hi))
  obtain ⟨_,p2,h2⟩ := writeKeyRun e nz h1 st key
  obtain ⟨_,_,p3,h3⟩ := innerEmit e nz (encoding c.q.length) h2 inner
  obtain ⟨u,p4,h4⟩ := finishBytesRun e h3
  refine ⟨u,(((p0.append p1).append p2).append p3).append p4,?_⟩
  have atEnd : c.origin+word (code (body c.q)).length+1+word (code c.q.length).length-c.state =
      place c.q := by
    rw [place,if_neg nz,headerEq e.valid,List.length_append,List.length_cons,
      Nat.add_comm (code c.q.length).length 1]
    simp only [Call.origin,start,word,GSAlloc.word,BitVec.ofNat_add]
    exact finishOffset c.state (chunk c.q) (word (code (body c.q)).length) (word (code c.q.length).length)
  rw [atEnd] at h4
  rw [encoded,encode,if_neg nz,headerEq e.valid,emit_append]
  exact h4

theorem choose (e : Boundary c p s) (h : Returned c p s t) :
    ∃ u, Segment c.base c.caller t (checkChunk c ++ if chunk c.q = 0 then [] else writePhase c) u ∧
      Ready c p s u 47 (place c.q) (encoded c p s) := by
  obtain ⟨u,path,z⟩ := checkChunkRun e h
  by_cases nz : chunk c.q = 0
  · rw [if_pos nz,List.append_nil]
    rw [if_pos nz,nz] at z
    rw [place,if_pos nz,encoded,encode,if_pos nz]
    exact ⟨u,path,z⟩
  rw [if_neg nz] at z ⊢
  obtain ⟨v,g,hg⟩ := writeRun e nz z
  exact ⟨v,path.append g,hg⟩

end Libp2p.GSRpc.RISCV64
