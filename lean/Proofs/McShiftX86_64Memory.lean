import Proofs.McShiftX86_64Segments
import Proofs.McShiftReference
import Proofs.McDropTailX86_64Equal
import Proofs.HeapFreeX86_64Memory
import Proofs.OnStreamCloseX86_64Ready
namespace Libp2p.McShift.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Row} {xs : List Row}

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
    Saved s q (write m (arg s+word i) v) :=
  changed h _ _ (fun _ z => .inr (.inl (asRegion.mp (subrange i hi z))))

theorem adjusted (st : Saved s q m) (x : Row) :
    Saved s q (prepare write (arg s) q.cfg x m) := by
  unfold prepare
  have a := packed st 0 x.heap.offset (by decide)
  simp [word] at a
  exact packed (packed (packed (packed a 8 _ (by decide)) 16 _ (by decide))
    24 _ (by decide)) 32 _ (by decide)

theorem going (st : Saved s q m) (x : Row) (b : Word) :
    Saved s q (save b s (prepare write (arg s) q.cfg x m)) := by
  unfold save
  exact changed (adjusted st x) (frame s) (b+141) (fun _ z => .inl (asRegion.mp z))

end Libp2p.McShift.X86_64
