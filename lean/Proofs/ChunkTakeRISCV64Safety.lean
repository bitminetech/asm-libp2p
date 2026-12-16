import Proofs.ChunkTakeRISCV64Book
noncomputable section
namespace Libp2p.ChunkTake.RISCV64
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


def Good (c : Call) (xs : List Observation) : Prop :=
  ∀ o ∈ xs, ∀ a n, o.data = some (a,n) → c.allowed a n

theorem Good.append {l r} (g : Good c l) (h : Good c r) : Good c (l++r) :=
  fun o ho => (List.mem_append.mp ho).elim (g o) (h o)

theorem Good.nil : Good c [] := by simp [Good]


theorem payloadGood {x y : Word} {n : Nat}
    (read : ∀ j < n, c.borrowed (address x j)) (write : ∀ j < n, c.payload (address y j)) :
    Good c (payloadTrace (copyStep c) x y n) := by
  induction n generalizing x y with
  | zero => exact Good.nil
  | succ n ih =>
    rw [payloadTrace]
    apply Good.append
    · have a : c.borrowed x := by simpa [address] using read 0 (by omega)
      have b : c.payload y := by simpa [address] using write 0 (by omega)
      simp [Good,copyStep,event]
      exact ⟨.inr ⟨rfl,.inl a⟩,.inr ⟨rfl,.inr b⟩⟩
    exact ih
      (fun j hj => by simpa [address,BitVec.ofNat_add,BitVec.add_assoc] using read (1+j) (by omega))
      (fun j hj => by simpa [address,BitVec.ofNat_add,BitVec.add_assoc] using write (1+j) (by omega))

theorem safe (e : Boundary c p s) (run : Run c p s t) : Safe c := by
  obtain ⟨_,_,_,bd,_⟩ := run
  have frame : c.allowed c.frame 8 := .inl ⟨rfl,.inr (.inl (.inl rfl))⟩
  have lim : c.allowed (c.input+8) 8 := .inl ⟨rfl,.inr (.inl (.inr (.inl rfl)))⟩
  have arg : c.allowed c.input 8 := .inl ⟨rfl,.inl rfl⟩
  have slot : c.allowed (c.input+16) 8 := .inl ⟨rfl,.inr (.inr (.inl rfl))⟩
  have shift : c.allowed (c.input+24) 8 := .inl ⟨rfl,.inr (.inr (.inr rfl))⟩
  have cell {a : Word} (ha : Cell c.state c.q a) : c.allowed a 8 :=
    .inl ⟨rfl,.inr (.inl (.inr (.inr ha)))⟩
  have cc := chunkCell e.valid c.state 0 (by decide) (by decide)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at cc
  have len := cell (chunkCell e.valid c.state 8 (by decide) (by decide))
  have sent := cell (chunkCell e.valid c.state 16 (by decide) (by decide))
  have head := cell (streamCell e.valid c.state 88 (by decide) (by decide))
  have tail := cell (streamCell e.valid c.state 96 (by decide) (by decide))
  have queued := cell (streamCell e.valid c.state 104 (by decide) (by decide))
  refine ⟨?_,?_⟩
  case refine_2 =>
    intro ok
    rw [if_neg (fun no : ¬complete c.q => no ok)] at bd
    exact HeapFree.RISCV64.safe bd.1
  have init : Good c (initial c) := by simp [Good,initial,event]; exact ⟨frame,arg,len,sent,lim⟩
  have limit : Good c (if remaining c.q < c.q.limit then [] else clamp c) := by
    split <;> simp [Good,clamp,event]
  have setup : Good c (prepareCopy c) := by simpa [Good,prepareCopy,event] using shift
  have loop : Good c (payloadTrace (copyStep c) c.src c.dst (count c.q).toNat) :=
    payloadGood (fun i hi => ⟨i,hi,rfl⟩) (fun i hi => ⟨i,hi,rfl⟩)
  have done : Good c (book c) := by simp [Good,book,event]
  have commit : Good c (commitHead c) := by
    simp [Good,commitHead,event]
    exact ⟨slot,queued,lim,sent,queued⟩
  change Good c (before c ++ afterCall c)
  refine Good.append (Good.append (((((init.append limit).append setup).append loop).append done).append commit) ?_) ?_
  · split
    · simp [Good,partialHead,event]
    apply Good.append
    · apply Good.append
      · simp [Good,removeHead,event]; exact ⟨cell cc,head⟩
      split
      · simpa [Good,clearTail,event] using tail
      exact Good.nil
    simp [Good,releasePhase,event]
  simpa [Good,afterCall,event] using frame

end Libp2p.ChunkTake.RISCV64
