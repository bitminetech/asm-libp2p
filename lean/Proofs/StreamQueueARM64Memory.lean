import Requirements.StreamQueueARM64Equal
import Proofs.GSAllocARM64Equal
import Proofs.IdxDelARM64Equal
import Proofs.StreamQueueReference
import Proofs.StreamQueueARM64Segments
namespace Libp2p.StreamQueue.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}



def postAlloc (_b : Word) (s : State) (q : Request) :=
  GSAlloc.expected Memory.write64 (ptr s) (arg s) q.heap (spill s (saved s))

def linked (b : Word) (s : State) (q : Request) :=
  enqueue Memory.write64 (ptr s) q (postAlloc b s q)

variable {P Q : Word → Prop}

theorem self (P : Word → Prop) (m : Memory) : Stable P m m :=
  Stable.refl _ _
theorem weaken (h : Stable P m n) (incl : ∀ x, P x → Q x) : Stable Q m n :=
  ⟨h.1,h.2.1,h.2.2.1,fun a ha => h.2.2.2 a (fun hp => ha (incl _ hp))⟩
theorem keep (h : Stable P m n) {a : Word} (away : Clear P a 8) :
    n.read64 a = m.read64 a :=
  h.read64 away
theorem wordStable (h : Stable P m n) {a v : Word} (cover : ∀ x, Bytes a 8 x → P x) :
    Stable P m (n.write64 a v) :=
  h.word (by rintro x ⟨j,hj⟩; exact cover _ ⟨j.val,j.isLt,hj⟩)
theorem localWord (h : Stable (localBytes s) s.mem n) {j : Nat} (hj : j+8 ≤ 48)
    (v : Word) : Stable (localBytes s) s.mem (n.write64 (frame s + word j) v) := by
  apply wordStable h
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨⟨j + i,by omega⟩,by simp only [word,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem savedStable (s : State) : Stable (localBytes s) s.mem (saved s) := by
  have h := localWord (s:=s) (self _ _) (j:=0) (by decide) (s.readReg64 .x29)
  simpa [saved,word] using localWord h (j:=8) (by decide) (s.readReg64 .lr)

theorem pairStable (s : State) : Stable (localBytes s) s.mem (pair s (saved s)) :=
  localWord (localWord (savedStable s) (j:=16) (by decide) _) (j:=24) (by decide) _
theorem spillStable (s : State) : Stable (localBytes s) s.mem (spill s (saved s)) :=
  localWord (pairStable s) (j:=32) (by decide) _

theorem byteStable {m n : Memory} {P : Word → Prop} (h : Stable P m n)
    {a : Word} (ha : P a) (x : Byte) : Stable P m (n.write8 a x) := by
  refine ⟨fun p => (write8_perm _ _ _ _).trans (h.1 p),
    fun _ _ r => PeerEvict.ARM64.writeByteReadable _ _ _ (h.2.1 _ _ r),
    fun p k => by rw [← h.2.2.1]; simp only [Memory.canWrite,write8_allPerm],?_⟩
  exact fun p out => (PeerEvict.ARM64.cellByteWrite n a p x (fun e => out (e.symm ▸ ha))).trans (h.2.2.2 _ out)


theorem widenLocal {q : Request} (h : Stable (localBytes s) s.mem n) : Stable (owned s q) s.mem n :=
  weaken h (fun _ x => .inl x)
theorem widenBefore (h : Stable (before s q) s.mem n) : Stable (owned s q) s.mem n :=
  weaken h (fun _ x => x.elim Or.inl (fun ha => .inr (.inl ha)))

theorem allocated (v : Valid q) (b : Word) (s : State) :
    Stable (Allocated (ptr s) (arg s) q) (spill s (saved s)) (postAlloc b s q) ∧
    Stable (HeapByte (ptr s) q) (Memory.write64 (spill s (saved s)) (arg s) q.offset) (postAlloc b s q) := by
  obtain ⟨xs,eq,onlyState⟩ := editsShape v
  have cover : ∀ x ∈ xs, x ∈ GSAlloc.reference q.heap :=
    fun x hx => by rw [eq]; exact List.mem_cons_of_mem _ hx
  unfold postAlloc GSAlloc.expected GSAlloc.applyEdits
  rw [eq,List.foldl_cons]
  generalize (spill s (saved s)) = m
  have a : Stable (Allocated (ptr s) (arg s) q) m (Memory.write64 m (arg s) q.offset) :=
    wordStable (self _ _) (fun _ x => .inl x)
  clear eq
  suffices ∀ n : Memory, Stable (Allocated (ptr s) (arg s) q) m n →
      Stable (HeapByte (ptr s) q) (Memory.write64 m (arg s) q.offset) n →
      Stable (Allocated (ptr s) (arg s) q) m (GSAlloc.applyEdits Memory.write64 (ptr s) (arg s) n xs) ∧
      Stable (HeapByte (ptr s) q) (Memory.write64 m (arg s) q.offset) (GSAlloc.applyEdits Memory.write64 (ptr s) (arg s) n xs) from
    this _ a (self _ _)
  clear a
  intro n a d
  induction xs generalizing n with
  | nil => exact ⟨a,d⟩
  | cons x xs ih =>
    obtain ⟨_|i,w⟩ := x
    · exact False.elim (onlyState _ List.mem_cons_self rfl)
    have hit : ∀ y, Bytes (ptr s+word i) 8 y → HeapByte (ptr s) q y :=
      fun y h => ⟨i,w,cover _ List.mem_cons_self,h⟩
    exact ih (fun z hz => onlyState z (List.mem_cons_of_mem _ hz))
      (fun z hz => cover z (List.mem_cons_of_mem _ hz)) (Memory.write64 n (ptr s+word i) w)
      (wordStable a (fun y h => .inr (hit y h))) (wordStable d hit)

theorem offsetRead (e : CallBoundary b s q) : (postAlloc b s q).read64 (arg s) = q.offset :=
  (keep (allocated e.valid b s).2 e.offsetApart).trans (readWordWrite _ _ _)

theorem allocStable (v : Valid q) (b : Word) (s : State) :
    Stable (before s q) s.mem (postAlloc b s q) := by
  have st := weaken (P:=localBytes s) (Q:=before s q) (spillStable s) (fun _ x => .inl x)
  have d := weaken (allocated v b s).1 (Q:=before s q) (fun _ x => .inr x)
  exact ⟨fun a => (d.1 a).trans (st.1 a),fun a n r => d.2.1 _ _ (st.2.1 a n r),fun a n => (d.2.2.1 a n).trans (st.2.2.1 a n),fun a h => (d.2.2.2 a h).trans (st.2.2.2 a h)⟩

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

end Libp2p.StreamQueue.ARM64
