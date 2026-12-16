import Proofs.MsPutRISCV64Equal
import Proofs.ChunkTakeRISCV64Frame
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


theorem sameRead (p : Mapping) (eq : t.mem = u.mem) : loadWord p t = loadWord p u :=
  HeapFree.RISCV64.sameRead p eq

open VarintLength.RISCV64 (patchByte patchWord_mem_congr)
open MsPut.RISCV64 (writeByte byte_congr)

def Delta (p : Mapping) (P : Address → Prop) (s t : Machine) :=
  ∀ a : Address, (∀ x, P x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

variable {P Q : Address → Prop}
theorem Delta.refl (p : Mapping) (P : Address → Prop) (s : Machine) : Delta p P s s := fun _ _ => rfl

theorem Delta.chain (a : Delta p P s t) (b : Delta p Q t u)
    (inc : ∀ x, Q x → P x) : Delta p P s u :=
  fun k hk => (b k (fun x h => hk x (inc x h))).trans (a k hk)

theorem Delta.byte (d : Delta p P s t) {a : Address} (h : P a) (v : Byte) :
    Delta p P s (writeByte p t a v) := by
  intro x hx
  simp only [writeByte,patchByte,Std.ExtHashMap.getElem?_insert,beq_iff_eq,BitVec.toNat_inj,
    if_neg (Ne.symm (hx a h)),d _ hx]

theorem Delta.word (e : Boundary c p s) {m : Machine} (d : Delta p P m t)
    {a : Address} (ok : c.writable a) (inc : ∀ i < 8, P (address a i)) (v : Address) :
    Delta p P m (storeWord p t a v) := by
  intro x hx
  refine (ShellPollSet.RISCV64.patchWord_outside t (p.physical a) v x ?_).trans (d _ hx)
  exact fun j hj eq => hx _ (inc j hj) (eq.trans (e.contiguous _ ok j hj).symm)

theorem Delta.view (d : Delta p P s t) {a : Address} (away : ∀ x, P x → p.physical a ≠ p.physical x) :
    (p.view t).byteAt a = (p.view s).byteAt a := congrArg (fun x : Option Byte => x.getD 0) (d _ away)

theorem Delta.same (d : Delta p P s t) (eq : u.mem = t.mem) : Delta p P s u := by
  intro x hx; rw [eq];exact d _ hx

theorem Delta.outside (e : Boundary c p s) {m : Machine} (d : Delta p P m t)
    (inc : ∀ x, P x → c.owned x) {a : Address} (ha : c.protected a) :
    (p.view t).byteAt a = (p.view m).byteAt a := d.view fun x hx => e.apart x (inc x hx) _ ha

theorem keepImage (e : Boundary c p s) (d : Delta p P s t) (inc : ∀ a, P a → c.owned a) :
    ImageMapped (p.view t) c.base := by
  intro j hj
  have len : image.length ≤ executableExtent := by decide +kernel
  exact (Delta.outside e d inc (.inl (region_contains_offset _ e.textValid j
    (Nat.lt_of_lt_of_le hj len)))).trans (e.image _ hj)

theorem storeEq {m : Machine} (h : t.mem = m.mem) (a v : Word) (p : Mapping) :
    (storeWord p t a v).mem = (storeWord p m a v).mem :=
  VarintLength.RISCV64.patchWord_mem_congr _ _ _ _ h



theorem Delta.widen (h : Delta p P s t) (inc : ∀ x, P x → Q x) : Delta p Q s t :=
  fun a ha => h a (fun x hx => ha _ (inc x hx))

def work (c : Call) (a : Word) := c.localMem.Contains a ∨ c.payload a
def changes (c : Call) (a : Word) := Edited c.state c.q a ∨ c.receipt.Contains a
def revised (c : Call) (a : Word) := work c a ∨ changes c a

theorem workOwned (a : Word) (h : work c a) : c.owned a :=
  h.elim (fun g => .inr (.inl g)) (fun g => .inr (.inr (.inr g)))

theorem within (e : Boundary c p s) (a : Word) (h : revised c a) : c.owned a := by
  rcases h with w|ch|r
  · exact workOwned a w
  · obtain ⟨i,si,⟨j,rfl⟩,_⟩ := editedSlot e.valid ch
    exact .inl (heapByte e si j.isLt)
  · exact .inr (.inr (.inl r))

theorem spillDelta (e : Boundary c p s) : Delta p (work c) s (spills c p s) :=
  Delta.word e (Delta.refl _ _ _) (.inl rfl) (fun _ hi => .inl (frameByte e hi)) _

theorem copyDelta (h : Delta p P s t) (read : Word → Byte) (src dst : Word) (n : Nat)
    (fit : ∀ j < n, P (address dst j)) :
    Delta p P s (copy read (writeByte p) src dst t n) := by
  induction n generalizing t src dst with
  | zero => exact h
  | succ k ih =>
    apply ih (h.byte (by simpa [address,word,HeapFree.word] using fit 0 (by omega)) (read src))
    intro j hj
    simpa [address,word,HeapFree.word,BitVec.ofNat_add,BitVec.add_assoc] using fit (1+j) (by omega)

theorem copiedDelta (e : Boundary c p s) : Delta p (work c) s (copied c p s) :=
  copyDelta (spillDelta e) _ _ _ _ (fun j hj => .inr ⟨j,hj,rfl⟩)

theorem workByte (e : Boundary c p s) (h : Delta p (work c) s t)
    {a : Word} (here : c.heap.Contains a ∨ c.receipt.Contains a) :
    (p.view t).byteAt a = (p.view s).byteAt a := by
  refine h.view fun x hx eq => ?_
  have same := e.injective _ _ (here.elim Or.inl (fun h => .inr (.inr (.inl h)))) (workOwned _ hx) eq
  subst x
  rcases hx with st|out
  · exact here.elim (fun h => e.disjoint _ h st) (e.distinct _ (.inr st))
  · exact here.elim (e.outputApart _ out).1 (e.outputApart _ out).2.2

theorem workWord (e : Boundary c p s) (h : Delta p (work c) s t)
    {a : Word} (here : a = c.slot ∨ Cell c.state c.q a) :
    loadWord p t a = loadWord p s a := by
  apply mapped_equal
  intro i hi
  apply workByte e h
  rcases here with rfl|⟨n,hn,rfl⟩
  · exact .inr (slotByte e hi)
  · exact .inl (heapByte e hn hi)

theorem requestWord (e : Boundary c p s) (h : Delta p c.owned s t)
    {a : Word} (whereAt : a = c.input ∨ c.extra a) :
    loadWord p t a = loadWord p s a := by
  apply mapped_equal
  intro i hi
  apply Delta.outside e h (fun _ x => x)
  rcases whereAt with rfl|extra
  · exact .inr (.inr (.inl (region_contains_offset _ e.argValid i hi)))
  · exact .inr (.inr (.inr (.inr ⟨a,extra,i,hi,rfl⟩)))

end Libp2p.ChunkTake.RISCV64
