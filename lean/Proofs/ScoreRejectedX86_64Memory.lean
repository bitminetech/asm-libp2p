import Proofs.ScoreRejectedX86_64Segments
import Proofs.ScoreInvalidX86_64Equal
import Proofs.HeapFreeX86_64Memory
import Proofs.OnStreamCloseX86_64Ready
namespace Libp2p.ScoreRejected.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Delivery} {xs : List Delivery}

theorem loaded {n : Mem} (e : Boundary r b s q) (h : Stable (owned s q) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩

variable {P Q : Val → Prop}

theorem widen (h : Stable P m n) (sub : ∀ a, P a → Q a) : Stable Q m n :=
  fun a out => h a (fun hp => out (sub _ hp))


theorem thenWrite {o : Mem} (h : Stable P m n) (g : Stable P n o) : Stable P m o :=
  fun a ha => (g a ha).trans (h a ha)

theorem slotEq (s : Cpu) : slot s = frame s + 8 := by unfold frame slot; bv_omega

abbrev peek := read
abbrev poke := write
theorem unchanged (m : Mem) (P : Word → Prop) : Stable P m m :=
  fun _ _ => rfl

theorem kept {P : Word → Prop} {m n : Mem} (h : Stable P m n) {x : Word}
    (g : ∀ a, AtByte x 8 a → ¬P a) : peek n x = peek m x :=
  h.read (fun a ha => g a (asRegion.mpr ha))

theorem changed {P : Word → Prop} {m n : Mem} (h : Stable P m n) (x v : Word)
    (g : ∀ a, AtByte x 8 a → P a) : Stable P m (poke n x v) :=
  h.word (fun a ha => g a (asRegion.mpr ha))

theorem freshWord {m : Mem} {x y : Word} (v : Word)
    (sep : ∀ a, AtByte x 8 a → ¬AtByte y 8 a) :
    peek (poke m y v) x = peek m x :=
  kept (changed (unchanged m (AtByte y 8)) y v (fun _ h => h)) sep

theorem stackRange {x : Word} {j : Nat} (ok : j+8 ≤ 64)
    (h : AtByte (frame s+word j) 8 x) : localBytes s x :=
  asRegion.mp (subrange j ok h)
def AtPC (s t : Cpu) (loc : Word) (m : Mem) :=
  t.rip = loc ∧ t.ms = none ∧ Kept s t ∧ t.regs.rsp = slot s ∧ t.mem = m


def Params (s t : Cpu) := t.regs.rdi = s.regs.rdi

theorem spilled (s : Cpu) : Stable (localBytes s) s.mem (spills s) := by
  unfold spills
  rw [slotEq]
  exact changed (unchanged _ _) _ _ (fun _ h => stackRange (j:=8) (by decide) h)

def Saved (s : Cpu) (q : Request) := Stable (edits s q) (spills s)

theorem full (st : Saved s q m) : Stable (owned s q) s.mem m :=
  thenWrite (widen (spilled s) (fun _ z => .inl z)) (widen st (fun _ z => .inr z))

theorem packed (h : Saved s q m) (i : Nat) (v : Word) (hi : i+8 ≤ 40) :
    Saved s q (write m (slot s+8+word i) v) :=
  changed h _ _ (fun _ z => .inr (.inl (asRegion.mp (subrange i hi z))))


theorem adjusted (st : Saved s q m) (a : Word) (x : Delivery) (xs : List Delivery) :
    Saved s q (prepare write (arg s) a x xs m) := by
  have h := packed (packed (packed st 0 (a+2) (by decide)) 8 (word xs.length)
    (by decide)) 16 (word x.peer) (by decide)
  simpa [word,prepare,arg,BitVec.sub_eq_add_neg,BitVec.add_assoc] using h

theorem going (st : Saved s q m) (x : Delivery) (xs : List Delivery) (b a : Word) :
    Saved s q (save b s (prepare write (arg s) a x xs m)) := by
  unfold save
  exact changed (adjusted st a x xs) (frame s) (b+78) (fun _ z => .inl (asRegion.mp z))
theorem apart {p a : Word} {i j : Nat} (hi : i+8 ≤ 64) (hj : j+8 ≤ 64)
    (diff : i+8 ≤ j ∨ j+8 ≤ i) (h : AtByte (p+word i) 8 a) : ¬AtByte (p+word j) 8 a := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := h
  rintro ⟨⟨y,hy⟩,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega


end Libp2p.ScoreRejected.X86_64
