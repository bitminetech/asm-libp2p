import Proofs.StreamQueueRISCV64Alloc
noncomputable section
namespace Libp2p.StreamQueue.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


def postAlloc (c : Call) (p : Mapping) (s : Machine) :=
  GSAlloc.expected (storeWord p) c.state c.key c.q.heap (spill c p (saved c p s))

theorem heapEq (p : Mapping) (a out : Word) (q : GSAlloc.Request) (eq : t.mem = s.mem) :
    (GSAlloc.expected (storeWord p) a out q t).mem = (GSAlloc.expected (storeWord p) a out q s).mem := by
  unfold GSAlloc.expected GSAlloc.applyEdits
  generalize GSAlloc.reference q = xs
  induction xs generalizing t s with
  | nil => exact eq
  | cons x xs ih => exact ih (storeEq eq)

theorem heapFrame (e : Boundary c p s) :
    Frame p (Allocated c.state c.key c.q) (spill c p (saved c p s)) (postAlloc c p s) ∧
    Frame p (HeapByte c.state c.q)
      (storeWord p (spill c p (saved c p s)) c.key c.q.offset) (postAlloc c p s) := by
  obtain ⟨xs,eq,onlyState⟩ := editsShape e.valid
  have cover : ∀ x ∈ xs, x ∈ GSAlloc.reference c.q.heap :=
    fun x hx => by rw [eq]; exact List.mem_cons_of_mem _ hx
  unfold postAlloc GSAlloc.expected GSAlloc.applyEdits
  rw [eq,List.foldl_cons]
  generalize spill c p (saved c p s) = m
  have a : Frame p (Allocated c.state c.key c.q) m (storeWord p m c.key c.q.offset) :=
    (storeFrame e.offsetMap).weaken (fun _ x => .inl x)
  clear eq
  suffices ∀ n : Machine, Frame p (Allocated c.state c.key c.q) m n →
      Frame p (HeapByte c.state c.q) (storeWord p m c.key c.q.offset) n →
      Frame p (Allocated c.state c.key c.q) m (GSAlloc.applyEdits (storeWord p) c.state c.key n xs) ∧
      Frame p (HeapByte c.state c.q) (storeWord p m c.key c.q.offset)
        (GSAlloc.applyEdits (storeWord p) c.state c.key n xs) from
    this _ a (Frame.refl _ _ _)
  clear a
  intro n a d
  induction xs generalizing n with
  | nil => exact ⟨a,d⟩
  | cons x xs ih =>
    obtain ⟨_|i,w⟩ := x
    · exact False.elim (onlyState _ List.mem_cons_self rfl)
    have hit : Frame p (HeapByte c.state c.q) n (storeWord p n (c.state+word i) w) :=
      (storeFrame (e.heapMap i w (cover _ List.mem_cons_self))).weaken
        (fun _ h => ⟨i,w,cover _ List.mem_cons_self,h⟩)
    exact ih (fun z hz => onlyState z (List.mem_cons_of_mem _ hz))
      (fun z hz => cover z (List.mem_cons_of_mem _ hz)) _
      (a.trans (hit.weaken (fun _ h => .inr h))) (d.trans hit)

theorem priorFrame (e : Boundary c p s) : Frame p c.prior s (postAlloc c p s) :=
  ((spillFrame e).weaken (fun _ h => .inl h)).trans ((heapFrame e).1.weaken (fun _ h => .inr h))

theorem priorOwned (c : Call) : ∀ a, c.prior a → c.owned a :=
  fun _ h => h.elim Or.inl (fun a => .inr (.inl a))

theorem offsetRead (e : Boundary c p s) (h : t.mem = (postAlloc c p s).mem) :
    loadWord p t c.key = c.q.offset :=
  (((heapFrame e).2.change h).wordEq e.offsetApart).trans
    (mapped_saved_word p _ _ _ e.offsetMap)

def AfterAlloc (c : Call) (p : Mapping) (s t : Machine) :=
  Live c p s t 8 ∧ t.regs.get? .x2 = some c.frame ∧ t.mem = (postAlloc c p s).mem

theorem alloc (e : Boundary c p s) (nz : c.q.count ≠ 0) (h : ToAlloc c p s t) :
    ∃ u, GSAlloc.RISCV64.Run c.alloc t u ∧ AfterAlloc c p s u := by
  obtain ⟨u,run,⟨st,pc,_,mem⟩,_⟩ := GSAlloc.RISCV64.verified (allocEntry e nz h)
  obtain ⟨base,_,_,sp,_,_,m⟩ := h
  have final : u.mem = (postAlloc c p s).mem := mem.trans (heapEq p c.state c.key c.q.heap m)
  exact ⟨_,run,⟨base.trans (allocStable st),((priorFrame e).change final).loaded e
    (priorOwned c),pc⟩,(st.registers .x2 rfl).trans sp,final⟩

end Libp2p.StreamQueue.RISCV64
