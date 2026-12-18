import Proofs.GossipPeerUpRISCV64Bound
noncomputable section
namespace Libp2p.GossipPeerUp.RISCV64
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

theorem saveSafe (e : Boundary c p s) : Permitted c (savePath c) := by
  intro o ho a width data
  simp only [savePath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl ⟨8,by decide,by decide,rfl⟩ : c.writable (c.frame+8))⟩
  · exact .inr ⟨rfl,(.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  · exact .inr ⟨rfl,(.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24))⟩
  · exact .inl ⟨rfl,.inr rfl⟩
  · exact .inl ⟨rfl,.inl (baseWrite e 1328 (by decide) (by decide))⟩
  · exact .inr ⟨rfl,(.inl ⟨32,by decide,by decide,rfl⟩ : c.writable (c.frame+32))⟩
  · exact .inr ⟨rfl,(peerWrite e 168 (by decide) (by decide))⟩
  · exact .inr ⟨rfl,(peerWrite e 176 (by decide) (by decide))⟩

theorem prepareSafe (e : Boundary c p s) : Permitted c (preparePath c) := by
  intro o ho a width data
  simp only [preparePath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  · exact .inl ⟨rfl,.inl (baseWrite e 1176 (by decide) (by decide))⟩
  · exact .inr ⟨rfl,(.inl ⟨56,by decide,by decide,rfl⟩ : c.writable (c.frame+56))⟩
  · exact .inr ⟨rfl,(.inl ⟨64,by decide,by decide,rfl⟩ : c.writable (c.frame+64))⟩
  · exact .inr ⟨rfl,(.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72))⟩
  · exact .inl ⟨rfl,.inl (.inl ⟨48,by decide,by decide,rfl⟩ : c.writable (c.frame+48))⟩

theorem planSafe (e : Boundary c p s) : Permitted c (planPath c) := by
  intro o ho a width data
  simp only [planPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  · exact .inl ⟨rfl,.inl (.inl ⟨32,by decide,by decide,rfl⟩ : c.writable (c.frame+32))⟩
  · exact .inl ⟨rfl,.inl (peerWrite e 8 (by decide) (by decide))⟩
  · exact .inl ⟨rfl,.inl (baseWrite e 1296 (by decide) (by decide))⟩
  · exact .inr ⟨rfl,(.inl ⟨48,by decide,by decide,rfl⟩ : c.writable (c.frame+48))⟩

theorem submitSafe (e : Boundary c p s) : Permitted c (submitPath c) := by
  intro o ho a width data
  simp only [submitPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl ⟨56,by decide,by decide,rfl⟩ : c.writable (c.frame+56))⟩
  · exact .inr ⟨rfl,(.inl ⟨64,by decide,by decide,rfl⟩ : c.writable (c.frame+64))⟩
  · exact .inr ⟨rfl,(.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72))⟩
  · exact .inl ⟨rfl,.inl (baseWrite e 1160 (by decide) (by decide))⟩
  · exact .inl ⟨rfl,.inl (baseWrite e 1208 (by decide) (by decide))⟩
  · exact .inr ⟨rfl,(.inl ⟨80,by decide,by decide,rfl⟩ : c.writable (c.frame+80))⟩

theorem inspectSafe (_e : Boundary c p s) : Permitted c (inspectPath c) := by
  intro o ho a width data
  simp only [inspectPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inl ⟨88,by decide,by decide,rfl⟩ : c.writable (c.frame+88))⟩

theorem resolveSafe (_e : Boundary c p s) : Permitted c (resolvePath c) := by
  intro o ho a width data
  simp only [resolvePath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩

theorem publishSafe (e : Boundary c p s) : Permitted c (publishPath c) := by
  intro o ho a width data
  simp only [publishPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  · exact .inl ⟨rfl,.inl (.inl ⟨32,by decide,by decide,rfl⟩ : c.writable (c.frame+32))⟩
  · exact .inl ⟨rfl,.inl (.inl ⟨96,by decide,by decide,rfl⟩ : c.writable (c.frame+96))⟩
  · exact .inr ⟨rfl,(peerWrite e 80 (by decide) (by decide))⟩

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


theorem allDirect (e : Boundary c p s) (path : List Observation) (hp : Block.code path ∈ route c) :
    Permitted c path := by
  unfold route at hp
  split at hp <;>
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      Block.code.injEq,reduceCtorEq,false_or,or_assoc] at hp
  · rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact saveSafe e
    · exact prepareSafe e
    · exact planSafe e
    · exact submitSafe e
    · exact inspectSafe e
    · exact finishSafe e
  · rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact saveSafe e
    · exact prepareSafe e
    · exact planSafe e
    · exact submitSafe e
    · exact inspectSafe e
    · exact resolveSafe e
    · exact publishSafe e
    · exact finishSafe e

theorem safe (e : Boundary c p s) (run : Run c p s t) (k : Block) (hk : k ∈ route c) :
    Safe c k := by
  obtain ⟨_,_,piece⟩ := pieceAt run hk
  cases k with
  | code path => exact allDirect e path hk
  | _ => exact childSafety e piece (by intro path h; cases h)


end Libp2p.GossipPeerUp.RISCV64
