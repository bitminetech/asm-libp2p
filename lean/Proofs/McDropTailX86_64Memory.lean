import Requirements.McDropTailX86_64Equal
import Proofs.HeapFreeX86_64Equal
import Proofs.IdxDelX86_64Equal
import Proofs.McDropTailReference
import Proofs.McDropTailX86_64Segments
namespace Libp2p.McDropTail.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




def postFree (b : Word) (s : Cpu) (q : Request) :=
  HeapFree.expected writeWord (ptr s) q.heap (spill b s s.mem)
def postMark (b : Word) (s : Cpu) (q : Request) :=
  (postFree b s q).writeSize .q (flag (ptr s) q) 0
def postCount (b : Word) (s : Cpu) (q : Request) :=
  (postMark b s q).writeSize .q (count (ptr s)) (word (q.used-1))
def postPush (b : Word) (s : Cpu) (q : Request) :=
  (postCount b s q).writeSize .q (slot s) (b+97)

variable {P Q : Word → Prop}

theorem self (P : Word → Prop) (m : Mem) : Stable P m m :=
  fun _ _ => rfl
theorem weaken (h : Stable P m n) (incl : ∀ x, P x → Q x) : Stable Q m n :=
  fun a ha => h a (fun hp => ha (incl _ hp))
theorem keep (h : Stable P m n) {a : Word} (away : Clear P a 8) :
    n.readSize .q a = m.readSize .q a :=
  h.read (by rintro _ ⟨j,hj,rfl⟩; exact away _ hj)
theorem wordStable (h : Stable P m n) {a v : Word} (cover : ∀ x, Byte a 8 x → P x) :
    Stable P m (n.writeSize .q a v) :=
  h.word cover
theorem localWord (h : Stable (localBytes s) s.mem n) {j : Nat} (hj : j+8 ≤ 64)
    (v : Word) : Stable (localBytes s) s.mem (n.writeSize .q (slot s + word j) v) := by
  apply wordStable h
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨j+i,by omega,by simp only [word,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem spillStable (s : Cpu) (b : Word) : Stable (localBytes s) s.mem (spill b s s.mem) := by
  have h := localWord (s:=s) (self _ _) (j:=40) (by decide) (ptr s)
  have g := localWord h (j:=48) (by decide) (arg s)
  simpa [spill,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using localWord g (j:=0) (by decide) (b+31)

theorem releaseStable (s : Cpu) (b : Word) (q : Request) :
    Stable (before s q) s.mem (postFree b s q) := by
  have h : Stable (before s q) s.mem (spill b s s.mem) :=
    weaken (spillStable s b) (fun _ x => Or.inl x)
  unfold postFree HeapFree.expected HeapFree.applyEdits
  generalize eq : HeapFree.reference q.heap = xs
  have cover : ∀ x ∈ xs, x ∈ HeapFree.reference q.heap := by rw [eq]; simp
  clear eq
  generalize spill b s s.mem = n at *
  induction xs generalizing n with
  | nil => exact h
  | cons x xs ih =>
    apply ih (fun x hx => cover x (List.mem_cons_of_mem _ hx))
    exact wordStable h (fun a ha => Or.inr ⟨x,cover x (by simp),ha⟩)

theorem markStable (s : Cpu) (b : Word) (q : Request) :
    Stable (marked s q) s.mem (postMark b s q) :=
  wordStable (weaken (releaseStable s b q) (fun _ x => Or.inl x)) (fun _ x => Or.inr x)

theorem countStable (s : Cpu) (b : Word) (q : Request) :
    Stable (prior s q) s.mem (postCount b s q) :=
  wordStable (weaken (markStable s b q) (fun _ x => Or.inl x)) (fun _ x => Or.inr x)

theorem pushed (s : Cpu) (b : Word) (q : Request) :
    Stable (prior s q) s.mem (postPush b s q) := by
  apply wordStable (countStable s b q)
  rintro _ ⟨i,hi,rfl⟩
  exact Or.inl (Or.inl (Or.inl ⟨i,by omega,rfl⟩))


theorem widenLocal {q : Request} (h : Stable (localBytes s) s.mem n) : Stable (owned s q) s.mem n :=
  weaken h (fun _ x => Or.inl (Or.inl (Or.inl (Or.inl x))))

theorem widenBefore (h : Stable (before s q) s.mem n) : Stable (owned s q) s.mem n :=
  weaken h (fun _ x => Or.inl (Or.inl (Or.inl x)))

theorem widenMarked (h : Stable (marked s q) s.mem n) : Stable (owned s q) s.mem n :=
  weaken h (fun _ x => Or.inl (Or.inl x))

theorem widenPrior (h : Stable (prior s q) s.mem n) : Stable (owned s q) s.mem n :=
  weaken h (fun _ x => Or.inl x)

theorem loaded {n : Mem} (e : Boundary r b s q) (h : Stable (owned s q) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.apart _ hz).2.1 ⟨i,List.mem_range.mp hi,rfl⟩




end Libp2p.McDropTail.X86_64
