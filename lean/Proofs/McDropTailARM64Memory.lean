import Requirements.McDropTailARM64Equal
import Proofs.HeapFreeARM64Equal
import Proofs.IdxDelARM64Equal
import Proofs.McDropTailReference
import Proofs.McDropTailARM64Segments
namespace Libp2p.McDropTail.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}



def postFree (_b : Word) (s : State) (q : Request) :=
  HeapFree.expected Memory.write64 (ptr s) q.heap (spill s (saved s))
def postMark (b : Word) (s : State) (q : Request) :=
  (postFree b s q).write64 (flag (ptr s) q) 0
def postCount (b : Word) (s : State) (q : Request) :=
  (postMark b s q).write64 (count (ptr s)) (word (q.used-1))
def postPush (b : Word) (s : State) (q : Request) :=
  postCount b s q

variable {P Q : Word → Prop}

theorem self (P : Word → Prop) (m : Memory) : Stable P m m :=
  Stable.refl _ _
theorem weaken (h : Stable P m n) (incl : ∀ x, P x → Q x) : Stable Q m n :=
  ⟨h.1,h.2.1,h.2.2.1,fun a ha => h.2.2.2 a (fun hp => ha (incl _ hp))⟩
theorem keep (h : Stable P m n) {a : Word} (away : Clear P a 8) :
    n.read64 a = m.read64 a :=
  h.read64 away
theorem wordStable (h : Stable P m n) {a v : Word} (cover : ∀ x, Byte a 8 x → P x) :
    Stable P m (n.write64 a v) :=
  h.word (by rintro x ⟨j,hj⟩; exact cover _ ⟨j.val,j.isLt,hj⟩)
theorem localWord (h : Stable (localBytes s) s.mem n) {j : Nat} (hj : j+8 ≤ 32)
    (v : Word) : Stable (localBytes s) s.mem (n.write64 (frame s + word j) v) := by
  apply wordStable h
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨⟨j+i,by omega⟩,by simp only [word,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem savedStable (s : State) : Stable (localBytes s) s.mem (saved s) := by
  have h := localWord (s:=s) (self _ _) (j:=0) (by decide) (s.readReg64 .x29)
  simpa [saved,word] using localWord h (j:=8) (by decide) (s.readReg64 .lr)

theorem spillStable (s : State) : Stable (localBytes s) s.mem (spill s (saved s)) :=
  localWord (localWord (savedStable s) (j:=16) (by decide) _) (j:=24) (by decide) _

theorem releaseStable (s : State) (b : Word) (q : Request) :
    Stable (before s q) s.mem (postFree b s q) := by
  have h : Stable (before s q) s.mem (spill s (saved s)) :=
    weaken (spillStable s) (fun _ x => Or.inl x)
  unfold postFree HeapFree.expected HeapFree.applyEdits
  generalize eq : HeapFree.reference q.heap = xs
  have cover : ∀ x ∈ xs, x ∈ HeapFree.reference q.heap := by rw [eq]; simp
  clear eq
  generalize spill s (saved s) = n at *
  induction xs generalizing n with
  | nil => exact h
  | cons x xs ih =>
    apply ih (fun x hx => cover x (List.mem_cons_of_mem _ hx))
    exact wordStable h (fun a ha => Or.inr ⟨x,cover x (by simp),ha⟩)

theorem markStable (s : State) (b : Word) (q : Request) :
    Stable (marked s q) s.mem (postMark b s q) :=
  wordStable (weaken (releaseStable s b q) (fun _ x => Or.inl x)) (fun _ x => Or.inr x)

theorem countStable (s : State) (b : Word) (q : Request) :
    Stable (prior s q) s.mem (postCount b s q) :=
  wordStable (weaken (markStable s b q) (fun _ x => Or.inl x)) (fun _ x => Or.inr x)

theorem pushed (s : State) (b : Word) (q : Request) :
    Stable (prior s q) s.mem (postPush b s q) := by
  exact countStable _ _ _


theorem widenLocal {q : Request} (h : Stable (localBytes s) s.mem n) : Stable (owned s q) s.mem n :=
  weaken h (fun _ x => Or.inl (Or.inl (Or.inl (Or.inl x))))

theorem widenBefore (h : Stable (before s q) s.mem n) : Stable (owned s q) s.mem n :=
  weaken h (fun _ x => Or.inl (Or.inl (Or.inl x)))

theorem widenMarked (h : Stable (marked s q) s.mem n) : Stable (owned s q) s.mem n :=
  weaken h (fun _ x => Or.inl (Or.inl x))

theorem widenPrior (h : Stable (prior s q) s.mem n) : Stable (owned s q) s.mem n :=
  weaken h (fun _ x => Or.inl x)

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




theorem loaded (e : CallBoundary b s q) (h : Stable (owned s q) s.mem n) : HasImage b n :=
  image_transport e.code (fun j => h.2.2.2 _ (fun ha => (e.apart _ ha).2 ⟨j,rfl⟩))

theorem frameAligned (e : CallBoundary b s q) : (frame s).toNat % 16 = 0 := by
  have := e.stackAlignment
  simp [frame,BitVec.toNat_sub]
  omega

end Libp2p.McDropTail.ARM64
