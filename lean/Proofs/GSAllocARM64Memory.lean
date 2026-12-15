import Proofs.OnStreamCloseARM64Ready
import Proofs.GSAllocARM64Segments
import Proofs.GSAllocWords
import Proofs.PeerEvictARM64Memory
namespace Libp2p.GSAlloc.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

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




theorem loaded (e : CallBoundary b s q) (st : Stable (owned s q) s.mem n) : HasImage b n :=
  image_transport e.code (fun j => st.2.2.2 _ (fun hx => (e.separate _ hx).1 ⟨j,rfl⟩))


theorem initial (s : State) (q : Request) : Stable (owned s q) s.mem s.mem :=
  Stable.refl _ _

def Kept (s t : State) := ambient t = ambient s ∧
  ∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

theorem keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
    i ≠ j := by intro eq; subst i; omega



abbrev Intact (s : State) (q : Request) (m : Memory) := Stable (owned s q) s.mem m

def Before (s : State) (q : Request) (m : Memory) :=
  Intact s q m ∧ Memory.read64 m (ptr s+1976) = word q.used

theorem intactStore (h : Intact s q m) {i : Nat} (si : Slot q i) (x : Word) :
    Intact s q (Memory.write64 m (ptr s+word i) x) :=
  h.word (fun _ a => .inr ⟨i,si,a⟩)

theorem output (s : State) (q : Request) (x : Word) :
    Intact s q (Memory.write64 s.mem (out s) x) :=
  (initial s q).word (fun _ a => .inl a)

theorem outputRead (e : CallBoundary b s q) {i : Nat} (si : Slot q i) (x : Word) :
    Memory.read64 (Memory.write64 s.mem (out s) x) (ptr s+word i) = Memory.read64 s.mem (ptr s+word i) := by
  have h : Stable (Contains (out s) 8) s.mem (Memory.write64 s.mem (out s) x) :=
    (Stable.refl _ _).word (fun _ a => a)
  exact h.read64 (fun j hj => e.output i si _ ⟨⟨j,hj⟩,rfl⟩)

theorem afterOut (e : CallBoundary b s q) (x : Word) :
    Before s q (Memory.write64 s.mem (out s) x) :=
  ⟨output _ _ _,(outputRead e (usageSlot e.valid) x).trans e.fields.used⟩

theorem Before.store (v : Valid q) (h : Before s q m) {i : Nat} (si : Slot q i) (ne : i ≠ 1976) (x : Word) :
    Before s q (Memory.write64 m (ptr s+word i) x) := by
  refine ⟨Libp2p.GSAlloc.ARM64.intactStore h.1 si x,Eq.trans ?_ h.2⟩
  have stable : Stable (Contains (ptr s+word i) 8) m (m.write64 (ptr s+word i) x) :=
    (Stable.refl _ _).word (fun _ a => a)
  apply stable.read64
  rintro y hy ⟨z,eq⟩
  exact apartWords v si (usageSlot v) ne (ptr s) z.isLt hy eq.symm


def Frame (s t : State) (pc : Word) :=
  t.pc = pc ∧ t.status = .Running ∧ Kept s t

def Loop (s t : State) (q : Request) (pc : Word) (k : Nat) (size : Word) :=
  Frame s t pc ∧ t.readReg64 .x0 = ptr s ∧ t.readReg64 .x1 = size ∧
  t.readReg64 .x3 = word k ∧ t.readReg64 .x4 = word (2^k) ∧ t.readReg64 .x5 = ptr s+word (head k) ∧
  t.readReg64 .x6 = word q.capacity

def Sizing (b : Word) (s t : State) (q : Request) (k : Nat) :=
  Loop s t q (b+24) k (word q.bytes) ∧ t.readReg64 .x2 = out s ∧ t.mem = s.mem

def Seeking (b : Word) (s t : State) (q : Request) (j k : Nat) :=
  Loop s t q (b+64) k (word (2^j)) ∧ t.readReg64 .x2 = out s ∧ t.mem = s.mem

def Selected (b : Word) (s t : State) (q : Request) (j k pos : Nat) :=
  Loop s t q (b+152) k (word (2^j)) ∧
  t.readReg64 .x7 = word pos ∧ t.readReg64 .x8 = ptr s+word (q.start+pos) ∧ t.readReg64 .x2 = out s ∧ Before s q t.mem

def Splitting (b : Word) (s t : State) (q : Request) (j k pos : Nat) :=
  Loop s t q (b+172) k (word (2^j)) ∧
  t.readReg64 .x7 = word pos ∧ t.readReg64 .x8 = ptr s+word (q.start+pos) ∧ Before s q t.mem

def Done (s t : State) (q : Request) :=
  Preserved s t ∧ ptr t = 0 ∧ Intact s q t.mem

theorem carryFlag (x y : Word) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  change (VarintLength.ARM64.compareFlags x y).c = _
  rw [OnStreamClose.ARM64.carry]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.lt_def]

theorem equalFlag (x y : Word) : (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  change (VarintLength.ARM64.compareFlags x y).z = _
  rw [ShellSize.ARM64.compare_zero]
  exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq,decide_eq_true_eq])

theorem nilFlag (x : Word) : (AddWithCarry64 x 1 false).2.z = decide (x = nilLink) := by
  simp [AddWithCarry64,nilLink,HeapFree.nilLink]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le x (by decide : 64 ≤ 65),BitVec.setWidth_eq]
  bv_omega


end Libp2p.GSAlloc.ARM64
