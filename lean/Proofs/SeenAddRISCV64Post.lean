import Proofs.SeenAddRISCV64Start
noncomputable section
namespace Libp2p.SeenAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open SeenFind (AtByte)

def Far (c : Call) (x : Address) :=
  c.outMem.Contains x ∨ ∃ i, 2008 ≤ i ∧ i < c.q.extent ∧ x = address c.state i

theorem farEdit (e : Boundary c p s) (x : Address) (h : Far c x) : c.edits x := by
  rcases h with h|⟨i,_,hi,rfl⟩
  · exact .inr h
  · exact .inl (region_contains_offset _ e.heapValid _ hi)

theorem farRead (e : Boundary c p s) (d : Delta p (Far c) t u) (i : Nat) (hi : i+8 ≤ 2008) :
    loadWord p u (c.state+word i) = loadWord p t (c.state+word i) := by
  have here := @statePart c p s e i (Nat.le_trans hi e.valid.header)
  apply Delta.read e d (fun _ h => .inr (farEdit e _ h)) (fun _ h => .inr (.inl (here h)))
  rintro x hx (out|⟨j,lo,up,eq⟩)
  · exact e.separate _ out (here hx)
  · obtain ⟨⟨k,hk⟩,rfl⟩ := hx
    have bound : c.state.toNat + c.q.extent ≤ 2^64 := e.heapValid
    unfold address word at eq
    bv_omega

structure Post (c : Call) (p : Mapping) (s t : Machine) : Prop where
  delta : Delta p c.edits (spills c p s) t
  table : loadWord p t (c.state+1368) = word c.q.entries
  cap : loadWord p t (c.state+1376) = word c.q.capacity
  used : loadWord p t (c.state+1536) = word (remaining c.q)

theorem Post.next (e : Boundary c p s) (h : Post c p s t) (d : Delta p (Far c) t u) : Post c p s u :=
  ⟨h.delta.chain d (farEdit e),(farRead e d 1368 (by decide)).trans h.table,
   (farRead e d 1376 (by decide)).trans h.cap,(farRead e d 1536 (by decide)).trans h.used⟩

theorem Post.cell (e : Boundary c p s) (h : Post c p s t) (i : Nat) (hi : i < 2*c.q.capacity) (v : Cell) :
    Post c p s (IdxDel.RISCV64.storeCell p t (IdxDel.cell c.index i) v) := by
  apply Post.next e h
  intro x hx
  apply MuxRst.RISCV64.patchU32_outside
  intro j hj
  rw [← show p.physical (address (IdxDel.cell c.index i) j) =
      p.physical (IdxDel.cell c.index i)+BitVec.ofNat 64 j from e.cells _ hi _ hj]
  apply hx
  have := e.valid.indexFit
  refine .inr ⟨c.q.index + i*4 + j,by omega,by omega,?_⟩
  unfold IdxDel.cell Call.index indexBase address word IdxDel.word
  rw [address_offset,address_offset,← Nat.add_assoc]

theorem countWord (c : Call) : c.writable (c.state+1536) := .inr (.inr (.inr (.inl rfl)))
theorem headWord (c : Call) : c.writable (c.state+1528) := .inr (.inr (.inl rfl))
theorem droppedPost (e : Boundary c p s) : Post c p s (dropped c p s) := by
  have tab := (readFixed e 1368 (by decide) (spillChange e)).trans e.inputs.table
  have cap := (readFixed e 1376 (by decide) (spillChange e)).trans e.inputs.capacity
  unfold dropped evict
  by_cases f : full c.q
  · have nz : c.q.used ≠ 0 := by have := e.valid.head; unfold full at f; omega
    rw [if_pos f,SeenDropTail.reference]
    simp only [dropRequest, if_neg nz]
    apply erasePreserves e.valid f _ c.index (Post c p s) (fun _ h => Post.cell e h)
    have hd := e.valid.header
    have safe (i : Nat) (hi : i+8 ≤ 1536) (v : Word) :
        loadWord p (storeWord p (spills c p s) (c.state+1536) v) (c.state+word i) =
          loadWord p (spills c p s) (c.state+word i) := by
      apply preserved e (countWord c) (fun _ h => .inr (.inl (statePart e (by omega) h)))
      rintro _ ⟨⟨j,hj⟩,rfl⟩ ⟨⟨k,hk⟩,eq⟩
      unfold word at eq; bv_omega
    refine ⟨Delta.word e (Delta.refl _ _ _) (countWord c) (fun j hj =>
      .inl (stateByte e (i:=1536) (by omega) j hj)) _,
      (safe 1368 (by decide) _).trans tab,(safe 1376 (by decide) _).trans cap,?_⟩
    rw [remaining,if_pos f]
    exact latest e _ (countWord c) _
  · rw [if_neg f]
    refine ⟨Delta.refl _ _ _,tab,cap,?_⟩
    rw [remaining,if_neg f]
    exact (readFixed e 1536 (by decide) (spillChange e)).trans e.inputs.used

theorem indexedPost (e : Boundary c p s) : Post c p s (indexed c p s) :=
  Post.cell e (droppedPost e) _ e.valid.add.search.last.2.1 _

theorem reportedPost (e : Boundary c p s) : Post c p s (reported c p s) :=
  Post.next e (indexedPost e) (Delta.word e (Delta.refl _ _ _) (.inr (.inl rfl)) (fun j hj =>
    .inl (region_contains_offset _ e.outputValid j hj)) _)

theorem rowWord (c : Call) (i : Nat) (align : i%8 = 0) (fit : i+8 ≤ 96) :
    c.writable (c.row+word i) := .inr (.inr (.inr (.inr ⟨i,align,fit,rfl⟩)))
theorem Post.write (e : Boundary c p s) (h : Post c p s t)
    (i : Nat) (align : i%8 = 0) (fit : i+8 ≤ 96) (v : Word) :
    Post c p s (storeWord p t (c.row+word i) v) := by
  apply Post.next e h
  apply Delta.word e (Delta.refl _ _ _) (rowWord c i align fit)
  intro j hj
  have := e.valid.rowFit
  refine .inr ⟨c.q.head*96+c.q.entries + i+j,by omega,by omega,?_⟩
  rw [Call.row,rowOffset]
  unfold address word
  rw [address_offset,address_offset,← Nat.add_assoc]

theorem Post.same (h : Post c p s t) (eq : u.mem = t.mem) : Post c p s u := by
  have g := sameRead p eq
  exact ⟨h.delta.same eq,by rw [g,h.table],by rw [g,h.cap],by rw [g,h.used]⟩

end Libp2p.SeenAdd.RISCV64
