import Models.IdxDelRISCV64Schedule
import Proofs.IdxDelBounds
noncomputable section
namespace Libp2p.IdxDel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)


set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem byteLength (b ptr : Word) (n : Nat) :
    (hashBytes b ptr n).length ≤ 9*n + 4 := by
  induction n generalizing ptr with
  | zero => simp [hashBytes,reduceTrace]
  | succ n ih =>
    have h := ih (ptr+1#64)
    rw [hashBytes,List.length_append]
    simp [byteTrace]
    omega

theorem roundsLength (b key : Word) (n : Nat) : (rounds b key n).length ≤ 10*n := by
  induction n with
  | zero => simp [rounds]
  | succ n ih =>
    rw [rounds,List.length_append]
    simp [roundTrace]
    omega

theorem hashLength (b key ptr : Word) (e : Entry) (h : e.length ≤ 32) :
    (hashTrace b key ptr e).length ≤ 950 := by
  have seen := byteLength b (ptr+8#64) e.length
  have bits := roundsLength b key 64
  simp [hashTrace,initTrace]
  omega

theorem nextLength (b key : Word) (q : Request) (i : Nat) :
    (nextTrace b key q i).length ≤ 5 := by
  unfold nextTrace
  split <;> simp [advanceTrace,wrapTrace]

theorem decisionLength (b : Word) (h j x : Nat) :
    (decideTrace b h j x).length ≤ 7 := by
  unfold decideTrace
  split <;> simp [sideTrace,lowTrace,highTrace,stayTrace,wrapLowTrace,wrapHighTrace]
  all_goals split <;> simp [sideTrace,lowTrace,highTrace,stayTrace,wrapLowTrace,wrapHighTrace]
  all_goals split <;> simp [stayTrace]

variable {q : Request}

theorem repairLength (b index key table : Word) (v : Valid q) (i h : Nat) (xs : List Entry)
    (sub : ∀ x ∈ xs, x ∈ q.target :: q.entries) :
    (repairTrace b index key table q i h xs).length ≤ 1000 * xs.length + 10 := by
  induction xs generalizing i h with
  | nil => simp [repairTrace,probeTrace,endTrace,clearTrace]
  | cons e es ih =>
    have bound := hashLength b key (row table q e) e (row_fits v (sub e (by simp))).2
    have nxt := nextLength b key q i
    have choose := decisionLength b h (pos q i) (home q e)
    have tail := ih (i+1)
    rw [repairTrace]
    split
    · have rest := tail (pos q i) (fun x hx => sub x (by simp [hx]))
      simp [probeTrace,occupiedTrace,checkTrace,moveTrace]
      omega
    · have rest := tail h (fun x hx => sub x (by simp [hx]))
      simp [probeTrace,occupiedTrace,checkTrace]
      omega

theorem eraseLength (b index key table : Word) (v : Valid q) (i : Nat) (xs : List Entry)
    (sub : ∀ x ∈ xs, x ∈ q.target :: q.entries) :
    (eraseTrace b index key table q i xs).length ≤ 1000 * xs.length + 10 := by
  induction xs generalizing i with
  | nil => simp [eraseTrace,probeTrace,endTrace]
  | cons e es ih =>
    have nxt := nextLength b key q i
    rw [eraseTrace]
    split
    · have rest := repairLength b index key table v (i+1) (pos q i) es (fun x hx => sub x (by simp [hx]))
      simp [probeTrace,occupiedTrace,matchTrace,beginTrace]
      omega
    · have rest := ih (i+1) (fun x hx => sub x (by simp [hx]))
      simp [probeTrace,occupiedTrace,matchTrace]
      omega

theorem traceBound (b index key table sp : Word) (v : Valid q) :
    (publicTrace b index key table sp q).length ≤ 1000*q.slots := by
  have init := hashLength b key (row table q q.target) q.target (row_fits v (by simp)).2
  have loop := eraseLength b index key table v 0 q.entries (fun _ h => List.mem_cons_of_mem _ h)
  have vacancy := v.vacancy
  simp [publicTrace,startTrace,foundHomeTrace,finishTrace]
  omega

end Libp2p.IdxDel.RISCV64
