import Proofs.GSSendMsgRISCV64Fill
noncomputable section
namespace Libp2p.GSSendMsg.RISCV64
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

theorem dataBound (c : Call) (a p : Word) (n : Nat) : (dataCopies c a p n).length ≤ 8*n+2 := by
  induction n generalizing a p with
  | zero => simp [dataCopies,dataDone]
  | succ n ih =>
    rw [dataCopies,List.length_append]
    have := ih (a+1) (p+1)
    simp only [dataByte,List.length_cons,List.length_nil]
    omega

theorem bound (v : Valid c.q) (run : Run c p s t) : (events c).length ≤ 7000 + 8*c.q.content.length := by
  have a := stepsBound (innerRound c) (by simp [innerRound]) (code (count c.q)).length
  have d := stepsBound (outerRound c) (by simp [outerRound]) (code (inner c.q)).length
  have h := writesBound (outerMore c) (outerLast c) (by intro; simp [outerMore])
    (by intro; simp [outerLast]) (c.origin+1) (code (inner c.q)).length
  have j := writesBound (innerMore c) (innerLast c) (by intro; simp [innerMore])
    (by intro; simp [innerLast]) (c.keyAt+1) (code (count c.q)).length
  have len := codeLimit (count c.q)
  have len' := codeLimit (inner c.q)
  have size := v.limit
  have dc := dataBound c (dataPtr c.state c.q) c.dataAt c.q.content.length
  have cp := copyBound c (source c.state c.q) (c.nameAt) c.q.name.length
  obtain ⟨_,m,_⟩ := run
  unfold events
  unfold Body at m
  obtain ⟨_,_,_,_,entry,_,_,rest⟩ := m
  have first := GSRpc.RISCV64.bound entry
  by_cases skip : place c.q = 0 <;> simp only [Dispatch,skip,↓reduceIte] at rest ⊢
  · simp only [before,saveBody,initial,reservePhase,checkPhase,exitPhase,List.length_append,List.length_cons,List.length_nil]
    omega
  obtain ⟨_,_,_,call⟩ := rest
  have last := GSPush.RISCV64.bound call
  simp only [before,saveBody,initial,reservePhase,checkPhase,fillPhase,prepareWrite,prepareData,writeKey,prepareCopy,queuePhase,exitPhase,List.length_append,List.length_cons,List.length_nil]
  omega


end Libp2p.GSSendMsg.RISCV64
