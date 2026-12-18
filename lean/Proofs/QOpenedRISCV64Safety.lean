import Proofs.QOpenedRISCV64Bound
noncomputable section
namespace Libp2p.QOpened.RISCV64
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
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl ⟨8,by decide,by decide,rfl⟩ : c.writable (c.frame+8))⟩
  · exact .inr ⟨rfl,(.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  · exact .inr ⟨rfl,(.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24))⟩
  · exact .inr ⟨rfl,(.inl ⟨32,by decide,by decide,rfl⟩ : c.writable (c.frame+32))⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
  · exact .inr ⟨rfl,(.inl ⟨40,by decide,by decide,rfl⟩ : c.writable (c.frame+40))⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr (.inr (rfl)))))⟩

theorem findSafe (_e : Boundary c p s) : Permitted c (findPath c) := by
  intro o ho a width data
  simp only [findPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl ⟨56,by decide,by decide,rfl⟩ : c.writable (c.frame+56))⟩

theorem checkSafe (_e : Boundary c p s) : Permitted c (checkPath c) := by
  intro o ho a width data
  simp only [checkPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inl ⟨48,by decide,by decide,rfl⟩ : c.writable (c.frame+48))⟩

theorem waitingSafe (e : Boundary c p s) (nz : localSlot c.q ≠ 0) : Permitted c (waitingPath c) := by
  intro o ho a width data
  simp only [waitingPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  · exact .inl ⟨rfl,.inl (dataWrite20 e nz)⟩

theorem transportSafe (e : Boundary c p s) (nz : localSlot c.q ≠ 0) : Permitted c (transportPath c) := by
  intro o ho a width data
  simp only [transportPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (dataWrite22 e nz)⟩
  · exact .inl ⟨rfl,.inl (baseWrite e 1296 (by decide) (by decide))⟩
  · exact .inl ⟨rfl,.inl (dataWrite28 e nz)⟩

theorem matchConnSafe (e : Boundary c p s) (nz : localSlot c.q ≠ 0) : Permitted c (matchConnPath c) := by
  intro o ho a width data
  simp only [matchConnPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (dataWrite31 e nz)⟩
  · exact .inl ⟨rfl,.inl (.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24))⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr (.inl rfl))))⟩

theorem kindSafe (_e : Boundary c p s) : Permitted c (kindPath c) := by
  intro o ho a width data
  simp only [kindPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inl ⟨40,by decide,by decide,rfl⟩ : c.writable (c.frame+40))⟩

theorem cancelSafe (_e : Boundary c p s) : Permitted c (cancelPath c) := by
  intro o ho a width data
  simp only [cancelPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl ⟨64,by decide,by decide,rfl⟩ : c.writable (c.frame+64))⟩
  · exact .inl ⟨rfl,.inl (.inl ⟨32,by decide,by decide,rfl⟩ : c.writable (c.frame+32))⟩

theorem cancelledSafe (_e : Boundary c p s) : Permitted c (cancelledPath c) := by
  intro o ho a width data
  simp only [cancelledPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction

theorem resolveSafe (_e : Boundary c p s) : Permitted c (resolvePath c) := by
  intro o ho a width data
  simp only [resolvePath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction

theorem foundSafe (_e : Boundary c p s) : Permitted c (foundPath c) := by
  intro o ho a width data
  simp only [foundPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72))⟩

theorem inspectSafe (e : Boundary c p s) (nz : inbound c.q ≠ 0) : Permitted c (inspectPath c) := by
  intro o ho a width data
  simp only [inspectPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  · exact .inl ⟨rfl,.inl (dataWrite50 e nz)⟩

theorem wireSafe (_e : Boundary c p s) : Permitted c (wirePath c) := by
  intro o ho a width data
  simp only [wirePath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inl ⟨40,by decide,by decide,rfl⟩ : c.writable (c.frame+40))⟩

theorem createSafe (_e : Boundary c p s) : Permitted c (createPath c) := by
  intro o ho a width data
  simp only [createPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl ⟨80,by decide,by decide,rfl⟩ : c.writable (c.frame+80))⟩
  · exact .inr ⟨rfl,(.inl ⟨88,by decide,by decide,rfl⟩ : c.writable (c.frame+88))⟩

theorem madeSafe (_e : Boundary c p s) : Permitted c (madePath c) := by
  intro o ho a width data
  simp only [madePath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inl ⟨48,by decide,by decide,rfl⟩ : c.writable (c.frame+48))⟩

theorem acceptSafe (_e : Boundary c p s) : Permitted c (acceptPath c) := by
  intro o ho a width data
  simp only [acceptPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction

theorem unwantedSafe (_e : Boundary c p s) : Permitted c (unwantedPath c) := by
  intro o ho a width data
  simp only [unwantedPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inl ⟨40,by decide,by decide,rfl⟩ : c.writable (c.frame+40))⟩

theorem rejectSafe (e : Boundary c p s) : Permitted c (rejectPath c) := by
  intro o ho a width data
  simp only [rejectPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  · exact .inl ⟨rfl,.inl (baseWrite e 1504 (by decide) (by decide))⟩

theorem rejectedSafe (_e : Boundary c p s) : Permitted c (rejectedPath c) := by
  intro o ho a width data
  simp only [rejectedPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction

theorem bindSafe (_e : Boundary c p s) : Permitted c (bindPath c) := by
  intro o ho a width data
  simp only [bindPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩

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

def Direct (c : Call) (xs : List Block) := ∀ os, Block.code os ∈ xs → Permitted c os ∧ os.length ≤ 80

theorem consDirect {xs : List Block} {os : List Observation} (a : Permitted c os)
    (n : os.length ≤ 80) (d : Direct c xs) : Direct c (.code os :: xs) := by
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

theorem finishDirect (e : Boundary c p s) : Direct c (finishRoute c) := by
  unfold finishRoute
  apply consDirect (finishSafe e) (by simp [finishPath])
  intro _ h; cases h

theorem bindDirect (e : Boundary c p s) : Direct c (bindRoute c) := by
  unfold bindRoute
  apply consDirect (bindSafe e) (by simp [bindPath])
  apply skipDirect (by intro _ h; cases h)
  apply consDirect (finishSafe e) (by simp [finishPath])
  intro _ h; cases h

theorem rejectDirect (e : Boundary c p s) : Direct c (rejectRoute c) := by
  unfold rejectRoute
  apply consDirect (rejectSafe e) (by simp [rejectPath])
  apply skipDirect (by intro _ h; cases h)
  apply consDirect (rejectedSafe e) (by simp [rejectedPath])
  apply consDirect (finishSafe e) (by simp [finishPath])
  intro _ h; cases h

theorem unwantedDirect (e : Boundary c p s) : Direct c (unwantedRoute c) := by
  unfold unwantedRoute
  apply consDirect (unwantedSafe e) (by simp [unwantedPath])
  split
  · exact finishDirect e
  · exact rejectDirect e

theorem kindDirect (e : Boundary c p s) : Direct c (kindRoute c) := by
  unfold kindRoute
  apply consDirect (kindSafe e) (by simp [kindPath])
  split
  · apply consDirect (cancelSafe e) (by simp [cancelPath])
    apply skipDirect (by intro _ h; cases h)
    apply consDirect (cancelledSafe e) (by simp [cancelledPath])
    apply consDirect (finishSafe e) (by simp [finishPath])
    intro _ h; cases h
  · exact bindDirect e

theorem matchDirect (e : Boundary c p s) (nz : localSlot c.q ≠ 0) : Direct c (matchRoute c) := by
  unfold matchRoute
  apply consDirect (matchConnSafe e nz) (by simp [matchConnPath])
  split
  · exact unwantedDirect e
  · exact kindDirect e

theorem transportDirect (e : Boundary c p s) (nz : localSlot c.q ≠ 0) : Direct c (transportRoute c) := by
  unfold transportRoute
  apply consDirect (transportSafe e nz) (by simp [transportPath])
  split
  · exact unwantedDirect e
  · exact matchDirect e nz

theorem waitingDirect (e : Boundary c p s) (nz : localSlot c.q ≠ 0) : Direct c (waitingRoute c) := by
  unfold waitingRoute
  apply consDirect (waitingSafe e nz) (by simp [waitingPath])
  split
  · exact unwantedDirect e
  · exact transportDirect e nz

theorem localDirect (e : Boundary c p s) : Direct c (localRoute c) := by
  unfold localRoute
  apply consDirect (findSafe e) (by simp [findPath])
  apply skipDirect (by intro _ h; cases h)
  apply consDirect (checkSafe e) (by simp [checkPath])
  split
  · exact unwantedDirect e
  · rename_i nz
    exact waitingDirect e nz

theorem createDirect (e : Boundary c p s) : Direct c (createRoute c) := by
  unfold createRoute
  apply consDirect (createSafe e) (by simp [createPath])
  apply skipDirect (by intro _ h; cases h)
  apply consDirect (madeSafe e) (by simp [madePath])
  split
  · exact unwantedDirect e
  · apply consDirect (acceptSafe e) (by simp [acceptPath])
    exact bindDirect e

theorem wireDirect (e : Boundary c p s) : Direct c (wireRoute c) := by
  unfold wireRoute
  apply consDirect (wireSafe e) (by simp [wirePath])
  split
  · exact finishDirect e
  · exact createDirect e

theorem inspectDirect (e : Boundary c p s) (nz : inbound c.q ≠ 0) : Direct c (inspectRoute c) := by
  unfold inspectRoute
  apply consDirect (inspectSafe e nz) (by simp [inspectPath])
  split
  · exact unwantedDirect e
  · exact wireDirect e

theorem inboundDirect (e : Boundary c p s) : Direct c (inboundRoute c) := by
  unfold inboundRoute
  apply consDirect (resolveSafe e) (by simp [resolvePath])
  apply skipDirect (by intro _ h; cases h)
  apply consDirect (foundSafe e) (by simp [foundPath])
  split
  · exact unwantedDirect e
  · rename_i nz
    exact inspectDirect e nz

theorem allDirect (e : Boundary c p s) : Direct c (route c) := by
  unfold route
  apply consDirect (saveSafe e) (by simp [savePath])
  split
  · exact inboundDirect e
  · exact localDirect e

theorem routeLength (c : Call) : (route c).length ≤ 20 := by
  simp only [route,finishRoute,bindRoute,rejectRoute,unwantedRoute,kindRoute,matchRoute,transportRoute,waitingRoute,localRoute,createRoute,wireRoute,inspectRoute,inboundRoute,List.length_cons,List.length_nil]
  repeat' split
  all_goals simp

theorem safe (e : Boundary c p s) (run : Run c p s t) (k : Block) (hk : k ∈ route c) :
    Safe c k ∧ Bounded c k := by
  obtain ⟨_,_,piece⟩ := pieceAt run hk
  cases k with
  | code path => exact allDirect e path hk
  | _ => exact childSafety piece (by intro path h; cases h)

end Libp2p.QOpened.RISCV64
