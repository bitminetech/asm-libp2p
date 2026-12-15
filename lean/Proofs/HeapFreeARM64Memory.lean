import Proofs.HeapFreeARM64Segments
import Proofs.HeapFreeWords
import Proofs.PeerEvictARM64Memory

namespace Libp2p.HeapFree.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable)
open VarintLength.ARM64 (ambient)
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {k : Block} {r : Chain} {m n : Memory}
theorem image_transport {base : Word} {m n : Memory} (image : HasImage base m)
    (equal : ∀ j : Fin (4 * words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    HasImage base n := by
  intro i
  obtain ⟨alignment, execute, bytes⟩ := image i
  have cell (j : Fin 4) :
      n.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) =
      m.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using equal ⟨4 * i.val + j.val, by omega⟩
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change n.cells (_ + 0#64) = m.cells (_ + 0#64) at h0
  change n.cells (_ + 1#64) = m.cells (_ + 1#64) at h1
  change n.cells (_ + 2#64) = m.cells (_ + 2#64) at h2
  change n.cells (_ + 3#64) = m.cells (_ + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨alignment,
    by simpa [Memory.canExec, Memory.allPerm, Memory.perm, Memory.rawPerm, BitVec.add_assoc, h0, h1, h2, h3] using execute,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using bytes⟩



abbrev Intact (s : State) (q : Request) (m : Memory) := Stable (owned s q) s.mem m

theorem loaded (e : CallBoundary b s q) (h : Intact s q m) : HasImage b m := by
  apply image_transport e.code
  intro j
  exact h.2.2.2 _ (fun a => (e.separate _ a).1 ⟨j,rfl⟩)

theorem rights (e : CallBoundary b s q) (h : Intact s q m) {i : Nat} (si : Slot q i) :
    m.canRead (ptr s+word i) 8 = true ∧ m.canWrite (ptr s+word i) 8 = true :=
  ⟨h.2.1 _ _ (e.rights _ si).1,(h.2.2.1 _ _).trans (e.rights _ si).2⟩

theorem store (h : Intact s q m) {i : Nat} (si : Slot q i) (x : Word) :
    Intact s q (m.write64 (ptr s+word i) x) :=
  h.word (fun _ a => ⟨i,si,a⟩)

theorem writes (h : Intact s q m) (xs : List Edit) (sx : ∀ x ∈ xs, Slot q x.1) :
    Intact s q (applyEdits Memory.write64 (ptr s) m xs) := by
  induction xs generalizing m with
  | nil => exact h
  | cons x xs ih =>
    exact ih (store h (sx _ List.mem_cons_self) x.2) (fun _ a => sx _ (List.mem_cons_of_mem _ a))

theorem law (v : Valid q) (base : Word) : SeparateWords q base Memory.read64 Memory.write64 := by
  intro m i j x si sj ne
  have stable : Stable (Contains (base+word i) 8) m (m.write64 (base+word i) x) :=
    (Stable.refl _ _).word (fun _ a => a)
  apply stable.read64
  rintro y hy ⟨z,eq⟩
  exact apartWords v si sj ne base z.isLt hy eq.symm

structure Ready (b : Word) (s t : State) (q : Request) (pc : Nat) : Prop where
  live : t.status = .Running
  code : t.pc = b+word pc
  intact : Intact s q t.mem

structure Loop (b : Word) (s t : State) (q : Request) (k : Block) (pc : Nat) : Prop
    extends Ready b s t q pc where
  heap : t.readReg64 .x2 = ptr s + word q.start
  pos : t.readReg64 .x3 = word k.pos
  size : t.readReg64 .x4 = word k.size
  cap : t.readReg64 .x5 = word q.capacity
  order : t.readReg64 .x6 = word k.order
  list : t.readReg64 .x7 = ptr s + word (head k.order)
  mask : t.readReg64 .x12 = flag

def Checked (b : Word) (s : State) (q : Request) (t : State) (es : List Observation) (u : State) :=
  Segment b t es u ∧ Safe s q es

theorem Checked.append {es fs : List Observation} {w : State}
    (a : Checked b s q t es u) (c : Checked b s q u fs w) :
    Checked b s q t (es ++ fs) w := by
  refine ⟨a.1.append c.1,?_⟩
  intro o ho
  exact (List.mem_append.mp ho).elim (a.2 _) (c.2 _)

theorem safeCons {p : Word} {xs : List Access} {es : List Observation} :
    Safe s q ((p,xs)::es) ↔ (∀ a ∈ xs, Inside (ptr s) (arg s) q a) ∧ Safe s q es := by
  simp [Safe]

theorem safeNil : Safe s q [] := by simp [Safe]

theorem plus (x : Word) (i j : Nat) : x + word i + word j = x + word (i+j) := by
  unfold word
  rw [BitVec.ofNat_add,BitVec.add_assoc]

theorem addEight (x : Word) (i : Nat) : x + word i + 8 = x + word (i+8) := plus x i 8

theorem addSixteen (x : Word) (i : Nat) : x + word i + 16 = x + word (i+16) := plus x i 16

theorem equalFlag (x y : Word) : (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  change (VarintLength.ARM64.compareFlags x y).z = _
  rw [ShellSize.ARM64.compare_zero]
  exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq,decide_eq_true_eq])

theorem lowerFlag (x y : Word) : (!(AddWithCarry64 x (~~~y) true).2.c) = decide (x.toNat < y.toNat) := by
  change (! (VarintLength.ARM64.compareFlags x y).c) = _
  rw [VarintLength.ARM64.compare_carry]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',←Bool.not_eq_true,decide_eq_true_eq,Nat.not_le]

theorem nilFlag (x : Word) : (AddWithCarry64 x 1 false).2.z = decide (x = nilLink) := by
  simp [AddWithCarry64,nilLink]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le x (by decide : 64 ≤ 65),BitVec.setWidth_eq]
  bv_omega

theorem doubleShift (v : Valid q) (h : k.InHeap q) :
    shift64 1 .LSL (word k.order).toNat = word k.size := by
  have bound := Nat.le_trans h.2.1 v.upper
  rw [exactWord (by omega)]
  simp [shift64,Nat.mod_eq_of_lt (by omega : k.order < 64),width,Block.size]

end Libp2p.HeapFree.ARM64
