import Proofs.StreamOpenRISCV64Verify
noncomputable section
namespace Libp2p.StreamOpen.RISCV64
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
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl ⟨8,by decide,by decide,rfl⟩ : c.writable (c.frame+8))⟩
  · exact .inr ⟨rfl,(.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  · exact .inr ⟨rfl,(.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24))⟩
  · exact .inr ⟨rfl,(.inl ⟨32,by decide,by decide,rfl⟩ : c.writable (c.frame+32))⟩
  · exact .inl ⟨rfl,.inr (.inl rfl)⟩
  · exact .inr ⟨rfl,(.inl ⟨48,by decide,by decide,rfl⟩ : c.writable (c.frame+48))⟩
  · exact .inr ⟨rfl,(connWrite e 8 (by decide) (by decide))⟩

theorem muxSafe (e : Boundary c p s) : Permitted c (muxPath c) := by
  intro o ho a width data
  simp only [muxPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(connWrite e 1488 (by decide) (by decide))⟩

theorem yamuxSafe (c : Call) : Permitted c (yamuxPath c) := by
  intro o ho a width data
  simp only [yamuxPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction

theorem bumpSafe (e : Boundary c p s) : Permitted c (bumpPath c) := by
  intro o ho a width data
  simp only [bumpPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(connWrite e 1488 (by decide) (by decide))⟩

theorem allocateSafe (c : Call) : Permitted c (allocatePath c) := by
  intro o ho a width data
  simp only [allocatePath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl ⟨56,by decide,by decide,rfl⟩ : c.writable (c.frame+56))⟩
  · exact .inr ⟨rfl,(.inl ⟨64,by decide,by decide,rfl⟩ : c.writable (c.frame+64))⟩

theorem inspectSafe (c : Call) : Permitted c (inspectPath c) := by
  intro o ho a width data
  simp only [inspectPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72))⟩

theorem configureSafe (e : Boundary c p s) (nz : slot c.q ≠ 0) : Permitted c (configurePath c) := by
  intro o ho a width data
  simp only [configurePath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  · exact .inr ⟨rfl,(.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24))⟩
  · exact .inr ⟨rfl,(.inl ⟨48,by decide,by decide,rfl⟩ : c.writable (c.frame+48))⟩
  · exact .inr ⟨rfl,(slotWrite e nz 24 (by decide) (by decide))⟩

theorem sendSafe (e : Boundary c p s) (nz : slot c.q ≠ 0) : Permitted c (sendPath c) := by
  intro o ho a width data
  simp only [sendPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inr (.inr (.inl rfl))⟩
  · exact .inr ⟨rfl,(slotWrite e nz 352 (by decide) (by decide))⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
  · exact .inr ⟨rfl,(slotWrite e nz 48 (by decide) (by decide))⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr (.inl rfl))))⟩
  · exact .inr ⟨rfl,(slotWrite e nz 288 (by decide) (by decide))⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr (.inr (rfl)))))⟩
  · exact .inr ⟨rfl,(slotWrite e nz 296 (by decide) (by decide))⟩
  · exact .inr ⟨rfl,(.inl ⟨56,by decide,by decide,rfl⟩ : c.writable (c.frame+56))⟩

theorem checkHeaderSafe (c : Call) : Permitted c (checkHeaderPath c) := by
  intro o ho a width data
  simp only [checkHeaderPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction

theorem proposeSafe (c : Call) : Permitted c (proposePath c) := by
  intro o ho a width data
  simp only [proposePath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩

theorem checkProposalSafe (c : Call) : Permitted c (checkProposalPath c) := by
  intro o ho a width data
  simp only [checkProposalPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction

theorem successSafe (c : Call) : Permitted c (successPath c) := by
  intro o ho a width data
  simp only [successPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl ⟨48,by decide,by decide,rfl⟩ : c.writable (c.frame+48))⟩

theorem cleanupSafe (e : Boundary c p s) (nz : slot c.q ≠ 0) : Permitted c (cleanupPath c) := by
  intro o ho a width data
  simp only [cleanupPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  · exact .inr ⟨rfl,(.inl ⟨48,by decide,by decide,rfl⟩ : c.writable (c.frame+48))⟩
  · exact .inr ⟨rfl,(.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24))⟩
  · exact .inl ⟨rfl,.inr (.inl rfl)⟩
  · exact .inr ⟨rfl,(.inl ⟨80,by decide,by decide,rfl⟩ : c.writable (c.frame+80))⟩
  · exact .inr ⟨rfl,(.inl ⟨56,by decide,by decide,rfl⟩ : c.writable (c.frame+56))⟩
  · exact .inr ⟨rfl,(.inl ⟨104,by decide,by decide,rfl⟩ : c.writable (c.frame+104))⟩
  · exact .inr ⟨rfl,(slotWrite e nz 288 (by decide) (by decide))⟩
  · exact .inr ⟨rfl,(.inl ⟨64,by decide,by decide,rfl⟩ : c.writable (c.frame+64))⟩
  · exact .inr ⟨rfl,(.inl ⟨88,by decide,by decide,rfl⟩ : c.writable (c.frame+88))⟩

theorem fieldsSafe (e : Boundary c p s) : Permitted c (fieldsPath c) := by
  intro o ho a width data
  simp only [fieldsPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(connWrite e 1520 (by decide) (by decide))⟩
  · exact .inr ⟨rfl,(.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72))⟩
  · exact .inr ⟨rfl,(connWrite e 1528 (by decide) (by decide))⟩
  · exact .inr ⟨rfl,(.inl ⟨160,by decide,by decide,rfl⟩ : c.writable (c.frame+160))⟩
  · exact .inr ⟨rfl,(connWrite e 1544 (by decide) (by decide))⟩
  · exact .inr ⟨rfl,(.inl ⟨168,by decide,by decide,rfl⟩ : c.writable (c.frame+168))⟩
  · exact .inr ⟨rfl,(connWrite e 1464 (by decide) (by decide))⟩
  · exact .inr ⟨rfl,(.inl ⟨176,by decide,by decide,rfl⟩ : c.writable (c.frame+176))⟩

theorem linksSafe (e : Boundary c p s) (nz : slot c.q ≠ 0) : Permitted c (linksPath c) := by
  intro o ho a width data
  simp only [linksPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(slotWrite e nz 24 (by decide) (by decide))⟩
  · exact .inr ⟨rfl,(.inl ⟨112,by decide,by decide,rfl⟩ : c.writable (c.frame+112))⟩
  · exact .inr ⟨rfl,(slotWrite e nz 96 (by decide) (by decide))⟩
  · exact .inr ⟨rfl,(.inl ⟨120,by decide,by decide,rfl⟩ : c.writable (c.frame+120))⟩
  · exact .inr ⟨rfl,(slotWrite e nz 104 (by decide) (by decide))⟩
  · exact .inr ⟨rfl,(.inl ⟨128,by decide,by decide,rfl⟩ : c.writable (c.frame+128))⟩
  · exact .inr ⟨rfl,(show c.writable (c.state+slot c.q) from by simpa [word] using (slotWrite e nz 0 (by decide) (by decide)))⟩
  · exact .inr ⟨rfl,(.inl ⟨136,by decide,by decide,rfl⟩ : c.writable (c.frame+136))⟩
  · exact .inr ⟨rfl,(slotWrite e nz 112 (by decide) (by decide))⟩
  · exact .inr ⟨rfl,(.inl ⟨144,by decide,by decide,rfl⟩ : c.writable (c.frame+144))⟩
  · exact .inr ⟨rfl,(.inl ⟨152,by decide,by decide,rfl⟩ : c.writable (c.frame+152))⟩

theorem successorSafe (e : Boundary c p s) : Permitted c (successorPath c) := by
  intro o ho a width data
  simp only [successorPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(baseWrite e)⟩

theorem retireSafe (c : Call) : Permitted c (retirePath c) := by
  intro o ho a width data
  simp only [retirePath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl ⟨96,by decide,by decide,rfl⟩ : c.writable (c.frame+96))⟩

theorem returnedSafe (c : Call) : Permitted c (returnedPath c) := by
  intro o ho a width data
  simp only [returnedPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction

theorem unusedSafe (c : Call) : Permitted c (unusedPath c) := by
  intro o ho a width data
  simp only [unusedPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  · exact .inr ⟨rfl,(.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24))⟩

theorem clearSafe (c : Call) : Permitted c (clearPath c) := by
  intro o ho a width data
  simp only [clearPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction

theorem finishSafe (c : Call) : Permitted c (finishPath c) := by
  intro o ho a width data
  simp only [finishPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl ⟨32,by decide,by decide,rfl⟩ : c.writable (c.frame+32))⟩
  · exact .inr ⟨rfl,(.inr (.inl rfl) : c.writable c.actions)⟩
  · exact .inr ⟨rfl,(.inl ⟨8,by decide,by decide,rfl⟩ : c.writable (c.frame+8))⟩

theorem pieceAt {k : Block} {ks : List Block} (h : Chain c p s t ks) (hk : k ∈ ks) :
    ∃ x y, Piece c p x y k := by
  induction ks generalizing s with
  | nil => contradiction
  | cons _ _ ih =>
    obtain ⟨x,part,g⟩ := h
    rcases List.mem_cons.mp hk with rfl|mem
    · exact ⟨_,_,part⟩
    · exact ih g mem

def Direct (c : Call) (ks : List Block) := ∀ path, Block.code path ∈ ks → Permitted c path
theorem allDirect (e : Boundary c p s) : Direct c (route c) := by
  have f : Direct c (failure c) := by
    intro path hp
    simp only [failure,List.mem_cons,List.not_mem_nil,or_false,Block.code.injEq] at hp
    rcases hp with rfl|rfl
    · exact clearSafe c
    · exact finishSafe c
  have cl (nz : slot c.q ≠ 0) : Direct c (cleanupRoute c) := by
    intro path hp
    simp only [cleanupRoute,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      Block.code.injEq,reduceCtorEq,false_or] at hp
    rcases hp with ((h|h)|h)|h
    · rcases h with rfl|rfl|rfl
      · exact cleanupSafe e nz
      · exact fieldsSafe e
      · exact linksSafe e nz
    · split at h
      · contradiction
      · have eq : path = successorPath c := by simpa using h
        subst path
        exact successorSafe e
    · rcases h with rfl|rfl
      · exact retireSafe c
      · exact returnedSafe c
    · exact f path h
  have pr (nz : slot c.q ≠ 0) : Direct c (proposalRoute c) := by
    intro path hp
    simp only [proposalRoute,List.mem_cons,Block.code.injEq,reduceCtorEq,false_or] at hp
    rcases hp with rfl|rfl|hp
    · exact proposeSafe c
    · exact checkProposalSafe c
    · split at hp
      · exact cl nz path hp
      · simp at hp
        rcases hp with rfl|rfl
        · exact successSafe c
        · exact finishSafe c
  have sel (nz : slot c.q ≠ 0) : Direct c (selectedRoute c) := by
    intro path hp
    simp only [selectedRoute,List.mem_cons,Block.code.injEq,reduceCtorEq,false_or] at hp
    rcases hp with rfl|rfl|rfl|hp
    · exact configureSafe e nz
    · exact sendSafe e nz
    · exact checkHeaderSafe c
    · split at hp
      · exact cl nz path hp
      · exact pr nz path hp
  intro path hp
  simp only [route,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    Block.code.injEq,reduceCtorEq,false_or] at hp
  rcases hp with ((rfl|h)|h)|h
  · exact saveSafe e
  · split at h
    · contradiction
    · simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Block.code.injEq] at h
      rcases h with (rfl|h)|rfl
      · exact muxSafe e
      · split at h
        · have eq : path = yamuxPath c := by simpa using h
          subst path
          exact yamuxSafe c
        · contradiction
      · exact bumpSafe e
  · rcases h with rfl|rfl
    · exact allocateSafe c
    · exact inspectSafe c
  · split at h
    · simp only [List.mem_cons,Block.code.injEq,reduceCtorEq,false_or] at h
      rcases h with rfl|h
      · exact unusedSafe c
      · exact f path h
    · rename_i nz
      exact sel nz path h

theorem safe (e : Boundary c p s) (run : Run c p s t) (k : Block) (hk : k ∈ route c) :
    Safe c k := by
  obtain ⟨_,_,piece⟩ := pieceAt run hk
  cases k with
  | code path => exact allDirect e path hk
  | _ => exact childSafety piece (by intro path h; cases h)

end Libp2p.StreamOpen.RISCV64
