import Proofs.McPutRISCV64Start
noncomputable section
namespace Libp2p.McPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 550000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open SeenFind (AtByte)

def Far (c : Call) (x : Address) :=
  c.nested.Contains x ∨ ∃ i, 1560 ≤ i ∧ i < c.q.extent ∧ x = address c.state i

theorem farEdit (e : Boundary c p s) (x : Address) (h : Far c x) : c.edits x := by
  rcases h with h|⟨i,_,hi,rfl⟩
  · exact .inr h
  · exact .inl (region_contains_offset _ e.heapValid _ hi)

theorem farRead (e : Boundary c p s) (d : Delta p (Far c) t u) (i : Nat) (hi : i+8 ≤ 1560) :
    loadWord p u (c.state+word i) = loadWord p t (c.state+word i) := by
  have here := @statePart c p s e i (by have := e.valid.header; omega)
  apply Delta.read e d (fun _ h => .inr (farEdit e _ h)) (fun _ h => .inr (.inl (here h)))
  rintro x hx (out|⟨j,lo,up,eq⟩)
  · exact e.separate _ out (here hx)
  · obtain ⟨⟨k,hk⟩,rfl⟩ := hx
    have bound : c.state.toNat + c.q.extent ≤ 2^64 := e.heapValid
    unfold address word at eq
    bv_omega

structure Post (c : Call) (p : Mapping) (s t : Machine) : Prop where
  delta : Delta p c.edits (spills c p s) t
  table : loadWord p t (c.state+1392) = word c.q.entries
  cap : loadWord p t (c.state+1400) = word c.q.capacity
  used : loadWord p t (c.state+1552) = word (remaining c.q)

theorem Post.next (e : Boundary c p s) (h : Post c p s t) (d : Delta p (Far c) t u) : Post c p s u :=
  ⟨h.delta.chain d (farEdit e),(farRead e d 1392 (by decide)).trans h.table,
   (farRead e d 1400 (by decide)).trans h.cap,(farRead e d 1552 (by decide)).trans h.used⟩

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

theorem countWord (c : Call) : c.writable (c.state+1552) := .inr (.inr (.inl rfl))
theorem headWord (c : Call) : c.writable (c.state+1544) := .inr (.inl rfl)
theorem rowWord (c : Call) (i : Nat) (align : i%8 = 0) (fit : i+8 ≤ stride c.q) :
    c.writable (c.row+word i) := .inr (.inr (.inr ⟨i,align,fit,rfl⟩))


def before (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (HeapFree.expected (storeWord p) c.state c.q.heap
    (McDropTail.RISCV64.spill c.drop p (McDropTail.RISCV64.saved c.drop p (spills c p s))))
    (McDropTail.flag c.state (dropRequest c.q)) 0

theorem beforeEq (c : Call) (p : Mapping) (s : Machine) :
    before c p s = storeWord p (HeapFree.expected (storeWord p) c.state c.q.heap
      (McDropTail.RISCV64.spill c.drop p (McDropTail.RISCV64.saved c.drop p (spills c p s))))
      (McDropTail.flag c.state ⟨c.q.heap,c.q.deletion,c.q.entries,c.q.index,c.q.capacity,c.q.head,c.q.used⟩) 0 := rfl

theorem beforeDelta (e : Boundary c p s) (f : full c.q) :
    Delta p (Far c) (spills c p s) (before c p s) := by
  have nested {m : Machine} (d : Delta p (Far c) (spills c p s) m)
      (i : Nat) (hi : i+8 ≤ 32) (v : Word) :
      Delta p (Far c) (spills c p s) (storeWord p m (c.frame-32+word i) v) := by
    intro x hx
    refine (ShellPollSet.RISCV64.patchWord_outside m _ _ _ ?_).trans (d _ hx)
    intro j hj eq
    apply hx _ _ (eq.trans (e.nestedMap i hi j hj).symm)
    apply Or.inl
    unfold address word
    rw [address_offset]
    exact region_contains_offset _ e.nestedValid _ (show i+j < 32 by omega)
  have saved := nested (Delta.refl _ _ _) 24 (by decide) (c.base+36)
  have state := nested saved 0 (by decide) c.state
  simp only [show word 0 = 0#64 from rfl,BitVec.add_zero] at state
  have ready := nested state 8 (by decide) (c.request+32)
  have edits (xs : List HeapFree.Edit) (sub : ∀ x ∈ xs, x ∈ HeapFree.reference c.q.heap)
      (m : Machine) (d : Delta p (Far c) (spills c p s) m) :
      Delta p (Far c) (spills c p s) (HeapFree.applyEdits (storeWord p) c.state m xs) := by
    induction xs generalizing m with
    | nil => exact d
    | cons x xs ih =>
      have hx := sub x (by simp)
      have fit := heapFit e.valid f x hx
      have hv : HeapFree.Valid c.q.heap := (e.valid.remove f).1.heap
      have al := ((HeapFree.outcome hv).2.2 x hx).1
      apply ih (fun y hy => sub y (by simp [hy])) (storeWord p m (c.state+word x.1) x.2)
      intro a ha
      refine (ShellPollSet.RISCV64.patchWord_outside m _ _ _ ?_).trans (d _ ha)
      intro j hj eq
      apply ha _ _ (eq.trans (e.heapMap _ fit.2 al j hj).symm)
      refine .inr ⟨x.1+j,by omega,by omega,?_⟩
      unfold address word
      rw [address_offset]
  unfold before McDropTail.flag
  rw [victim e.valid f]
  refine Delta.word e (edits _ (fun _ h => h) _ ready)
    (rowWord c 72 (by decide) (by unfold stride;omega)) ?_ _
  intro j hj
  have := e.valid.rowFit
  have lo : 80 ≤ stride c.q := by unfold stride;omega
  refine .inr ⟨position c.q+72+j,by omega,by omega,?_⟩
  change address (address (address c.state (position c.q)) 72) j = _
  unfold address word
  rw [address_offset,address_offset,← Nat.add_assoc]

theorem droppedPost (e : Boundary c p s) : Post c p s (dropped c p s) := by
  have tab := (readFixed e 1392 (by decide) (spillChange e)).trans e.inputs.table
  have cap := (readFixed e 1400 (by decide) (spillChange e)).trans e.inputs.capacity
  unfold dropped evict
  by_cases f : full c.q
  · have nz : c.q.used ≠ 0 := by have := e.valid.head; unfold full at f; omega
    rw [if_pos f,McDropTail.reference]
    rw [if_neg (show (dropRequest c.q).used ≠ 0 from nz)]
    simp only [McDropTail.retireRow,McDropTail.count,McDropTail.cells,dropRequest,id]
    rw [← beforeEq c p s]
    refine erasePreserves e.valid f (IdxDel.RISCV64.storeCell p) c.index (Post c p s) (fun _ h => Post.cell e h) ?_
    have hd := e.valid.header
    have d := beforeDelta e f
    have safe (i : Nat) (hi : i+8 ≤ 1552) (v : Word) :
        loadWord p (storeWord p (before c p s) (c.state+1552) v) (c.state+word i) =
          loadWord p (spills c p s) (c.state+word i) := by
      refine Eq.trans ?_ (farRead e d i (by omega))
      apply preserved e (countWord c) (fun _ h => .inr (.inl (statePart e (by omega) h)))
      rintro _ ⟨⟨j,hj⟩,rfl⟩ ⟨⟨k,hk⟩,eq⟩
      unfold word at eq; bv_omega
    refine ⟨Delta.word e (d.widen (Q:=c.edits) (farEdit e)) (countWord c) (fun j hj =>
      .inl (stateByte e (i:=1552) (by omega) j hj)) (word (c.q.used-1)),
      (safe 1392 (by decide) _).trans tab,(safe 1400 (by decide) _).trans cap,?_⟩
    rw [remaining,if_pos f]
    exact latest e (before c p s) (countWord c) (word (c.q.used-1))
  · rw [if_neg f]
    refine ⟨Delta.refl _ _ _,tab,cap,?_⟩
    rw [remaining,if_neg f]
    exact (readFixed e 1552 (by decide) (spillChange e)).trans e.inputs.used

theorem indexedPost (e : Boundary c p s) : Post c p s (indexed c p s) :=
  Post.cell e (droppedPost e) _ e.valid.add.search.last.2.1 _

theorem Post.write (e : Boundary c p s) (h : Post c p s t)
    (i : Nat) (align : i%8 = 0) (fit : i+8 ≤ stride c.q) (v : Word) :
    Post c p s (storeWord p t (c.row+word i) v) := by
  apply Post.next e h
  apply Delta.word e (Delta.refl _ _ _) (rowWord c i align fit)
  intro j hj
  have := e.valid.rowFit
  refine .inr ⟨position c.q + i+j,by omega,by omega,?_⟩
  rw [Call.row,row]
  unfold address word
  rw [address_offset,address_offset,← Nat.add_assoc]

theorem Post.same (h : Post c p s t) (eq : u.mem = t.mem) : Post c p s u := by
  have g := sameRead p eq
  exact ⟨h.delta.same eq,by rw [g,h.table],by rw [g,h.cap],by rw [g,h.used]⟩

end Libp2p.McPut.RISCV64
