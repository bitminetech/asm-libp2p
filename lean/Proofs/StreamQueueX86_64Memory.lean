import Requirements.StreamQueueX86_64Equal
import Proofs.GSAllocX86_64Equal
import Proofs.IdxDelX86_64Equal
import Proofs.StreamQueueReference
import Proofs.StreamQueueX86_64Segments
namespace Libp2p.StreamQueue.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




def postAlloc (b : Word) (s : Cpu) (q : Request) :=
  GSAlloc.expected writeWord (ptr s) (arg s) q.heap (spill b s s.mem)

def linked (b : Word) (s : Cpu) (q : Request) :=
  enqueue writeWord (ptr s) q (postAlloc b s q)

variable {P Q : Word → Prop}

theorem self (P : Word → Prop) (m : Mem) : Stable P m m :=
  fun _ _ => rfl
theorem weaken (h : Stable P m n) (incl : ∀ x, P x → Q x) : Stable Q m n :=
  fun a ha => h a (fun hp => ha (incl _ hp))
theorem keep (h : Stable P m n) {a : Word} (away : Clear P a 8) :
    n.readSize .q a = m.readSize .q a :=
  h.read (by rintro _ ⟨j,hj,rfl⟩; exact away _ hj)
theorem wordStable (h : Stable P m n) {a v : Word} (cover : ∀ x, Bytes a 8 x → P x) :
    Stable P m (n.writeSize .q a v) :=
  h.word cover
theorem localWord (h : Stable (localBytes s) s.mem n) {j : Nat} (hj : j+8 ≤ 64)
    (v : Word) : Stable (localBytes s) s.mem (n.writeSize .q (slot s + word j) v) := by
  apply wordStable h
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨j + i,by omega,by simp only [word,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem oneStable (s : Cpu) :
    Stable (localBytes s) s.mem (s.mem.writeSize .q (frame s+32) (ptr s)) := by
  simpa [slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using
    localWord (s:=s) (self _ _) (j:=40) (by decide) (ptr s)
theorem pairStable (s : Cpu) : Stable (localBytes s) s.mem (pair s s.mem) := by
  simpa [pair,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using
    localWord (oneStable s) (j:=48) (by decide) (arg s)
theorem tripleStable (s : Cpu) : Stable (localBytes s) s.mem (triple s s.mem) := by
  simpa [triple,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using
    localWord (pairStable s) (j:=56) (by decide) (src s)
theorem spillStable (s : Cpu) (b : Word) : Stable (localBytes s) s.mem (spill b s s.mem) := by
  simpa [spill,word] using localWord (tripleStable s) (j:=0) (by decide) (b+33)

theorem byteStable (h : Stable P m n) {a : Val} (ha : P a) (x : Byte) :
    Stable P m (n.write a x) := fun p out =>
  (Mem.read_write_ne n a p x (fun e => out (e.symm ▸ ha))).trans (h _ out)



theorem widenLocal {q : Request} (h : Stable (localBytes s) s.mem n) : Stable (owned s q) s.mem n :=
  weaken h (fun _ x => .inl x)
theorem widenBefore (h : Stable (before s q) s.mem n) : Stable (owned s q) s.mem n :=
  weaken h (fun _ x => x.elim Or.inl (fun ha => .inr (.inl ha)))

theorem allocated (v : Valid q) (b : Word) (s : Cpu) :
    Stable (Allocated (ptr s) (arg s) q) (spill b s s.mem) (postAlloc b s q) ∧
    Stable (HeapByte (ptr s) q) (writeWord (spill b s s.mem) (arg s) q.offset) (postAlloc b s q) := by
  obtain ⟨xs,eq,onlyState⟩ := editsShape v
  have cover : ∀ x ∈ xs, x ∈ GSAlloc.reference q.heap :=
    fun x hx => by rw [eq]; exact List.mem_cons_of_mem _ hx
  unfold postAlloc GSAlloc.expected GSAlloc.applyEdits
  rw [eq,List.foldl_cons]
  generalize (spill b s s.mem) = m
  have a : Stable (Allocated (ptr s) (arg s) q) m (writeWord m (arg s) q.offset) :=
    wordStable (self _ _) (fun _ x => .inl x)
  clear eq
  suffices ∀ n : Mem, Stable (Allocated (ptr s) (arg s) q) m n →
      Stable (HeapByte (ptr s) q) (writeWord m (arg s) q.offset) n →
      Stable (Allocated (ptr s) (arg s) q) m (GSAlloc.applyEdits writeWord (ptr s) (arg s) n xs) ∧
      Stable (HeapByte (ptr s) q) (writeWord m (arg s) q.offset) (GSAlloc.applyEdits writeWord (ptr s) (arg s) n xs) from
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
      (fun z hz => cover z (List.mem_cons_of_mem _ hz)) (writeWord n (ptr s+word i) w)
      (wordStable a (fun y h => .inr (hit y h))) (wordStable d hit)

theorem offsetRead (e : Boundary r b s q) : (postAlloc b s q).readSize .q (arg s) = q.offset :=
  (keep (allocated e.valid b s).2 e.offsetApart).trans (readStored _ _ _)

theorem allocStable (v : Valid q) (b : Word) (s : Cpu) :
    Stable (before s q) s.mem (postAlloc b s q) := by
  have st := weaken (P:=localBytes s) (Q:=before s q) (spillStable s b) (fun _ x => .inl x)
  have d := weaken (allocated v b s).1 (Q:=before s q) (fun _ x => .inr x)
  exact fun a h => (d a h).trans (st a h)

theorem loaded {n : Mem} (e : Boundary r b s q) (h : Stable (owned s q) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.apart _ hz).2.1 ⟨i,List.mem_range.mp hi,rfl⟩




end Libp2p.StreamQueue.X86_64
