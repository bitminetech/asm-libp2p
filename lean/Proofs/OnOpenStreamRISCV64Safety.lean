import Proofs.OnOpenStreamRISCV64Bound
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

theorem saveSafe (_e : Boundary c p s) : Permitted c (savePath c) := by
  intro o ho a width data
  simp only [savePath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl ⟨8,by decide,by decide,rfl⟩ : c.writable (c.frame+8))⟩
  · exact .inr ⟨rfl,(.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  · exact .inr ⟨rfl,(.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24))⟩
  · exact .inr ⟨rfl,(.inl ⟨32,by decide,by decide,rfl⟩ : c.writable (c.frame+32))⟩
  · exact .inr ⟨rfl,(.inl ⟨40,by decide,by decide,rfl⟩ : c.writable (c.frame+40))⟩

theorem checkSafe (_e : Boundary c p s) : Permitted c (checkPath c) := by
  intro o ho a width data
  simp only [checkPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72))⟩

theorem inspectSafe (e : Boundary c p s) (nz : peer c.q ≠ 0) : Permitted c (inspectPath c) := by
  intro o ho a width data
  simp only [inspectPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  · exact .inl ⟨rfl,.inl (peerWrite e nz)⟩
  · exact .inl ⟨rfl,.inl (baseWrite e 1296 (by decide) (by decide))⟩
  · exact .inr ⟨rfl,(.inl ⟨48,by decide,by decide,rfl⟩ : c.writable (c.frame+48))⟩
  · exact .inl ⟨rfl,.inl (connWrite e nz)⟩

theorem prepareSafe (_e : Boundary c p s) : Permitted c (preparePath c) := by
  intro o ho a width data
  simp only [preparePath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl ⟨40,by decide,by decide,rfl⟩ : c.writable (c.frame+40))⟩
  · exact .inl ⟨rfl,.inl (.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24))⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr (Or.inr rfl))))⟩
  · exact .inr ⟨rfl,(.inl ⟨64,by decide,by decide,rfl⟩ : c.writable (c.frame+64))⟩
  · exact .inr ⟨rfl,(.inl ⟨80,by decide,by decide,rfl⟩ : c.writable (c.frame+80))⟩

theorem reserveSafe (_e : Boundary c p s) : Permitted c (reservePath c) := by
  intro o ho a width data
  simp only [reservePath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inl ⟨56,by decide,by decide,rfl⟩ : c.writable (c.frame+56))⟩

theorem prepareCopySafe (_e : Boundary c p s) : Permitted c (prepareCopyPath c) := by
  intro o ho a width data
  simp only [prepareCopyPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  · exact .inl ⟨rfl,.inl (.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24))⟩
  · exact .inl ⟨rfl,.inl (.inl ⟨80,by decide,by decide,rfl⟩ : c.writable (c.frame+80))⟩
  · exact .inr ⟨rfl,(.inl ⟨88,by decide,by decide,rfl⟩ : c.writable (c.frame+88))⟩
  · exact .inr ⟨rfl,(.inl ⟨112,by decide,by decide,rfl⟩ : c.writable (c.frame+112))⟩
  · exact .inr ⟨rfl,(.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72))⟩
  · exact .inr ⟨rfl,(.inl ⟨96,by decide,by decide,rfl⟩ : c.writable (c.frame+96))⟩
  · exact .inr ⟨rfl,(.inl ⟨104,by decide,by decide,rfl⟩ : c.writable (c.frame+104))⟩

theorem submitSafe (_e : Boundary c p s) : Permitted c (submitPath c) := by
  intro o ho a width data
  simp only [submitPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inl ⟨48,by decide,by decide,rfl⟩ : c.writable (c.frame+48))⟩
  · exact .inr ⟨rfl,(.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72))⟩
  · exact .inr ⟨rfl,(.inl ⟨80,by decide,by decide,rfl⟩ : c.writable (c.frame+80))⟩
  · exact .inl ⟨rfl,.inl (.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24))⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr (Or.inl rfl))))⟩
  · exact .inr ⟨rfl,(.inl ⟨88,by decide,by decide,rfl⟩ : c.writable (c.frame+88))⟩
  · exact .inl ⟨rfl,.inl (.inl ⟨56,by decide,by decide,rfl⟩ : c.writable (c.frame+56))⟩
  · exact .inr ⟨rfl,(.inl ⟨96,by decide,by decide,rfl⟩ : c.writable (c.frame+96))⟩
  · exact .inl ⟨rfl,.inl (.inl ⟨64,by decide,by decide,rfl⟩ : c.writable (c.frame+64))⟩
  · exact .inr ⟨rfl,(.inl ⟨104,by decide,by decide,rfl⟩ : c.writable (c.frame+104))⟩
  · exact .inl ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩

theorem inspectOpenSafe (_e : Boundary c p s) : Permitted c (inspectOpenPath c) := by
  intro o ho a width data
  simp only [inspectOpenPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inl ⟨112,by decide,by decide,rfl⟩ : c.writable (c.frame+112))⟩

theorem requestSafe (_e : Boundary c p s) : Permitted c (requestPath c) := by
  intro o ho a width data
  simp only [requestPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72))⟩
  · exact .inr ⟨rfl,(.inl ⟨80,by decide,by decide,rfl⟩ : c.writable (c.frame+80))⟩
  · exact .inl ⟨rfl,.inl (.inl ⟨32,by decide,by decide,rfl⟩ : c.writable (c.frame+32))⟩

theorem checkRoomSafe (_e : Boundary c p s) : Permitted c (checkRoomPath c) := by
  intro o ho a width data
  simp only [checkRoomPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
theorem reportSafe (e : Boundary c p s) (fit : ShellEvent.Fits (action c.q)) : Permitted c (reportPath c) := by
  intro o ho a width data
  simp only [reportPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inl ⟨32,by decide,by decide,rfl⟩ : c.writable (c.frame+32))⟩
  · exact .inl ⟨rfl,.inl (actionHeader e 8 (by decide) (by decide))⟩
  · exact .inl ⟨rfl,.inl (actionHeader e 16 (by decide) (by decide))⟩
  · exact .inl ⟨rfl,.inl (.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24))⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr (Or.inl rfl))))⟩
  · exact .inr ⟨rfl,(actionWrite e fit 16 (by decide) (by decide))⟩
  · exact .inl ⟨rfl,.inl (.inl ⟨40,by decide,by decide,rfl⟩ : c.writable (c.frame+40))⟩
  · exact .inr ⟨rfl,(actionWrite e fit 24 (by decide) (by decide))⟩

theorem finishSafe (_e : Boundary c p s) : Permitted c (finishPath c) := by
  intro o ho a width data
  simp only [finishPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inl ⟨8,by decide,by decide,rfl⟩ : c.writable (c.frame+8))⟩

theorem pieceAt {k : Block} {ks : List Block} (h : Chain c p s t ks) (hk : k ∈ ks) :
    ∃ x y, Piece c p x y k := by
  induction ks generalizing s with
  | nil => contradiction
  | cons _ _ ih =>
    obtain ⟨x,part,g⟩ := h
    rcases List.mem_cons.mp hk with rfl|mem
    · exact ⟨_,_,part⟩
    · exact ih g mem

def Direct (c : Call) (xs : List Block) := ∀ os, Block.code os ∈ xs → Permitted c os ∧ os.length ≤ 91

theorem consDirect {xs : List Block} {os : List Observation} (a : Permitted c os)
    (n : os.length ≤ 91) (d : Direct c xs) : Direct c (.code os :: xs) := by
  intro path hp
  rcases List.mem_cons.mp hp with h|h
  · cases h; exact ⟨a,n⟩
  · exact d path h

theorem skipDirect {xs : List Block} {k : Block} (h : ∀ os, k ≠ .code os) (d : Direct c xs) :
    Direct c (k::xs) := by
  intro path hp
  rcases List.mem_cons.mp hp with g|g
  · exact (h path g.symm).elim
  · exact d path g

theorem finishDirect (e : Boundary c p s) : Direct c [.code (finishPath c)] :=
  consDirect (finishSafe e) (by simp [finishPath]) (by intro _ h; contradiction)

theorem failureDirect (e : Boundary c p s) : Direct c (failureRoute c) := by
  unfold failureRoute
  rw [List.append_assoc]
  apply consDirect (requestSafe e) (by simp [requestPath])
  apply skipDirect (by intro _ h; cases h)
  apply consDirect (checkRoomSafe e) (by simp [checkRoomPath])
  split
  · rename_i fit
    exact consDirect (reportSafe e fit) (by simp [reportPath]) (finishDirect e)
  · exact finishDirect e

theorem streamDirect (e : Boundary c p s) : Direct c (streamRoute c) := by
  unfold streamRoute
  apply consDirect (prepareCopySafe e) (by simp [prepareCopyPath])
  apply skipDirect (by intro _ h; cases h)
  apply consDirect (submitSafe e) (by simp [submitPath])
  apply skipDirect (by intro _ h; cases h)
  apply consDirect (inspectOpenSafe e) (by simp [inspectOpenPath])
  split
  · exact failureDirect e
  · exact finishDirect e

theorem heapDirect (e : Boundary c p s) : Direct c (heapRoute c) := by
  unfold heapRoute
  apply consDirect (prepareSafe e) (by simp [preparePath])
  apply skipDirect (by intro _ h; cases h)
  apply consDirect (reserveSafe e) (by simp [reservePath])
  split
  · exact failureDirect e
  · exact streamDirect e

theorem allDirect (e : Boundary c p s) : Direct c (route c) := by
  unfold route
  apply consDirect (saveSafe e) (by simp [savePath])
  apply skipDirect (by intro _ h; cases h)
  apply consDirect (checkSafe e) (by simp [checkPath])
  split
  · exact failureDirect e
  · rename_i nz
    apply consDirect (inspectSafe e nz) (by simp [inspectPath])
    split
    · exact failureDirect e
    · exact heapDirect e

theorem routeLength (c : Call) : (route c).length ≤ 18 := by
  simp only [route,heapRoute,streamRoute,failureRoute,List.length_append,List.length_cons,List.length_nil]
  split <;> repeat' first | split | simp [List.length_append] <;> done

theorem safe (e : Boundary c p s) (run : Run c p s t) (k : Block) (hk : k ∈ route c) :
    Safe c k ∧ Bounded c k := by
  obtain ⟨_,_,piece⟩ := pieceAt run hk
  cases k with
  | code path => exact allDirect e path hk
  | _ => exact childSafety piece (by intro path h; cases h)

end Libp2p.OnOpenStream.RISCV64
