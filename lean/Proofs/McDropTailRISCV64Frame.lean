import Proofs.VarintLengthRISCV64Call
import Proofs.HeapFreeRISCV64Equal
import Proofs.SeenDropTailRISCV64Enter
import Proofs.McDropTailRISCV64Branch
noncomputable section
namespace Libp2p.McDropTail.RISCV64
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

variable {P Q : Word → Prop}
def Frame (p : Mapping) (P : Word → Prop) (s t : Machine) :=
  ∀ a : Address, (∀ x, P x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

theorem Frame.refl (p : Mapping) (P : Word → Prop) (s : Machine) : Frame p P s s :=
  fun _ _ => rfl
theorem Frame.weaken (h : Frame p P s t) (f : ∀ x, P x → Q x) : Frame p Q s t :=
  fun a ha => h a (fun x hx => ha x (f x hx))
theorem Frame.trans (h : Frame p P s t) (l : Frame p P t u) : Frame p P s u :=
  fun a ha => (l a ha).trans (h a ha)
theorem Frame.change (h : Frame p P s t) (eq : u.mem = t.mem) : Frame p P s u := by
  intro a ha
  rw [eq]; exact h _ ha
theorem Frame.byteEq (h : Frame p P s t) (x : Word) (diff : ¬Alias p P x) :
    (p.view t).byteAt x = (p.view s).byteAt x :=
  congrArg (fun v : Option (BitVec 8) => v.getD 0)
    (h (p.physical x) (fun a ha eq => diff ⟨a,ha,eq⟩))
theorem Frame.wordEq (h : Frame p P s t) {x : Word} (diff : Clear (Alias p P) x 8) :
    loadWord p t x = loadWord p s x :=
  mapped_equal 8 (fun j hj => h.byteEq _ (diff j hj))
theorem Frame.loaded (h : Frame p P s t) (e : Boundary c p s) (inc : ∀ x, P x → c.owned x) :
    ImageMapped (p.view t) c.base :=
  fun j hj => ((h.weaken inc).byteEq _ (e.apart j hj)).trans (e.image j hj)

theorem storeEq {a v : Word} (mem : t.mem = s.mem) :
    (storeWord p t a v).mem = (storeWord p s a v).mem :=
  VarintLength.RISCV64.patchWord_mem_congr _ _ _ _ mem

theorem storeFrame {a v : Word} (cont : ∀ j < 8, p.physical (a+word j) = p.physical a+word j) :
    Frame p (Byte a 8) t (storeWord p t a v) := by
  intro x hx
  apply ShellPollSet.RISCV64.patchWord_outside
  intro j hj eq
  exact hx _ ⟨j,hj,rfl⟩ (eq.trans (cont j hj).symm)
theorem writeFrame (e : Boundary c p s) {a v : Word} (ok : c.writable a) (t : Machine) :
    Frame p (Byte a 8) t (storeWord p t a v) := storeFrame (e.contiguous a ok)
theorem stackFrame (e : Boundary c p s) {a v : Word} (ok : c.stackWord a) (t : Machine) :
    Frame p c.localBytes t (storeWord p t a v) :=
  (writeFrame e (.inl ok) t).weaken (fun _ j => ⟨_,ok,j⟩)
theorem savedFrame (e : Boundary c p s) : Frame p c.localBytes s (saved c p s) :=
  stackFrame e (.inr (.inr rfl)) s
theorem spillFrame (e : Boundary c p s) : Frame p c.localBytes s (spill c p (saved c p s)) :=
  ((savedFrame e).trans (stackFrame e (.inl rfl) _)).trans (stackFrame e (.inr (.inl rfl)) _)

theorem stored (e : Boundary c p s) {a v : Word} (ok : c.writable a) (eq : t.mem = (storeWord p u a v).mem) :
    loadWord p t a = v :=
  ((Frame.refl p (fun _ => False) (storeWord p u a v)).change eq).wordEq
    (fun _ _ ⟨_,h,_⟩ => h) |>.trans (mapped_saved_word p u a v (e.contiguous a ok))

def released (c : Call) (p : Mapping) (s : Machine) :=
  HeapFree.expected (storeWord p) c.state c.q.heap (spill c p (saved c p s))
def marked (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (released c p s) (flag c.state c.q) 0
def counted (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (marked c p s) (count c.state) (word (c.q.used-1))
def Call.before (c : Call) (x : Word) := c.localBytes x ∨ HeapByte c.state c.q x ∨ Byte (flag c.state c.q) 8 x

theorem heapEq (p : Mapping) (a : Word) (q : HeapFree.Request) (eq : t.mem = s.mem) :
    (HeapFree.expected (storeWord p) a q t).mem = (HeapFree.expected (storeWord p) a q s).mem := by
  unfold HeapFree.expected HeapFree.applyEdits
  generalize HeapFree.reference q = xs
  induction xs generalizing t s with
  | nil => exact eq
  | cons x xs ih => exact ih (storeEq eq)

theorem heapFrame (e : Boundary c p s) :
    Frame p (HeapByte c.state c.q) (spill c p (saved c p s)) (released c p s) := by
  unfold released HeapFree.expected HeapFree.applyEdits
  generalize h : HeapFree.reference c.q.heap = xs
  have cover : ∀ x ∈ xs, x ∈ HeapFree.reference c.q.heap := by rw [h]; simp
  clear h
  generalize spill c p (saved c p s) = m
  induction xs generalizing m with
  | nil => exact Frame.refl _ _ _
  | cons x xs ih =>
    have hx := cover x (by simp)
    exact ((storeFrame (t:=m) (v:=x.2) (e.heapMap x hx)).weaken
      (Q:=HeapByte c.state c.q) (fun _ j => ⟨x,hx,j⟩)).trans
        (ih (fun _ h => cover _ (List.mem_cons_of_mem _ h)) _)

theorem releasedFrame (e : Boundary c p s) : Frame p c.before s (released c p s) :=
  ((spillFrame e).weaken (fun _ h => Or.inl h)).trans
    ((heapFrame e).weaken (fun _ h => Or.inr (Or.inl h)))
theorem markFrame (e : Boundary c p s) : Frame p c.before s (marked c p s) :=
  (releasedFrame e).trans ((writeFrame e (.inr (.inl rfl)) _).weaken (fun _ h => Or.inr (Or.inr h)))
theorem beforePrior (c : Call) : ∀ x, c.before x → c.prior x := by
  rintro _ (h|h|h)
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
theorem countFrame (e : Boundary c p s) : Frame p c.prior s (counted c p s) :=
  ((markFrame e).weaken (beforePrior c)).trans
    ((writeFrame e (.inr (.inr rfl)) _).weaken (fun _ h => Or.inr (Or.inr (Or.inr h))))

end Libp2p.McDropTail.RISCV64
