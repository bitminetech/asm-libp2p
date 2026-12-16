import Proofs.PruneToX86_64Segments
import Proofs.GSSendPruneX86_64Equal
import Proofs.HeapFreeX86_64Memory
namespace Libp2p.PruneTo.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




variable {m n : Mem}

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

def AtPC (s t : Cpu) (loc stack : Word) (m : Mem) :=
  t.rip = loc ∧ t.ms = none ∧ Kept s t ∧ t.regs.rsp = stack ∧ t.mem = m

theorem freshWord {m : Mem} {x y : Word} (v : Word)
    (sep : ∀ a, AtByte x 8 a → ¬AtByte y 8 a) :
    peek (poke m y v) x = peek m x :=
  kept (changed (unchanged m (AtByte y 8)) y v (fun _ h => h)) sep

theorem stackRange {x : Word} {j : Nat} (ok : j+8 ≤ 112)
    (h : AtByte (frame s+word j) 8 x) : Region (frame s) 112 x :=
  asRegion.mp (subrange j ok h)
theorem apart {p a : Word} {i j : Nat} (hi : i+8 ≤ 112) (hj : j+8 ≤ 112)
    (diff : i+8 ≤ j ∨ j+8 ≤ i) (h : AtByte (p+word i) 8 a) : ¬AtByte (p+word j) 8 a := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := h
  rintro ⟨⟨y,hy⟩,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega




def localBytes (s : Cpu) := Region (frame s) 112
theorem spilled (s : Cpu) : Stable (localBytes s) s.mem (spills s) :=
  changed (unchanged _ _) (slot s) s.regs.rdi (fun _ h => stackRange (j:=8) (by decide) h)

theorem original (e : Boundary r b s q) {a : Word} (h : fields s q a) :
    peek (spills s) a = peek s.mem a := by
  apply kept (spilled s)
  intro x z hx
  exact (e.data a (.inl h) x (asRegion.mp z)).elim (e.disjoint x hx).1 (e.disjoint x hx).2

def extra (s : Cpu) (q : Request) (a : Word) :=
  edits s q a ∨ AtByte (frame s+word 24) 88 a ∨ AtByte (frame s) 8 a
def Saved (s : Cpu) (q : Request) := Stable (extra s q) (spills s)

theorem extraOwned {a : Word} (h : extra s q a) : owned s q a := by
  rcases h with h|h|h
  · exact .inr h
  · exact .inl (asRegion.mp (subrange 24 (by decide : 24+88 ≤ 112) h))

  · exact .inl (stackRange (j:=0) (by decide) (by simpa [word] using h))

theorem full (h : Saved s q m) : Stable (owned s q) s.mem m :=
  thenWrite (widen (spilled s) (fun _ => Or.inl)) (widen h (fun _ => extraOwned))

theorem packed (h : Saved s q m) (i : Nat) (lo : 24 ≤ i) (hi : i+8 ≤ 112) (v : Word) :
    Saved s q (poke m (frame s+word i) v) := by
  apply changed h
  intro a ha
  have eq : frame s+word i = frame s+word 24+word (i-24) := by
    unfold word
    rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_sub_of_le lo]
  rw [eq] at ha
  exact .inr (.inl (subrange (i-24) (by omega) ha))

theorem extension (e : Boundary r b s q) : Saved s q (poke (spills s) (cell s.regs.rdi q+16) (deadline q)) :=
  changed (unchanged _ _) _ _ (fun _ h => .inl (.inl (.inr (.inl (e.cellData _ (asRegion.mp h))))))

theorem savedJoin (e : Boundary r b s q) : Saved s q (joined s q) := by
  have d := packed (extension e) 72 (by decide) (by decide) (peerOffset q)
  have d := packed d 80 (by decide) (by decide) (topicOffset q)
  exact packed d 24 (by decide) (by decide) q.duration

theorem readSlot (e : Boundary r b s q) (h : Saved s q m) (i : Nat) (hi : i+8 ≤ 24) (lo : 8 ≤ i) :
    peek m (frame s+word i) = peek (spills s) (frame s+word i) := by
  apply kept h
  intro a ha u
  rcases u with u|u|u
  · exact e.reserved a (asRegion.mp (subrange i (by omega) ha)) u
  · obtain ⟨⟨x,hx⟩,rfl⟩ := ha
    obtain ⟨⟨y,hy⟩,eq⟩ := u
    simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
    have z := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat] at z
    omega

  · exact apart (j:=0) (i:=i) (by omega) (by decide) (.inr lo) ha (by simpa [word] using u)

theorem push (h : Saved s q m) (v : Word) : Saved s q (write m (frame s) v) :=
  changed h (frame s) v (fun _ z => .inr (.inr z))
theorem above (count flight : Val) (flags : Flags) :
    Cc.eval .a (Flags.sub .q count flight flags) = decide (flight.toNat < count.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Flags.subResult, Flags.fromResult,
    Value.uval, Value.isZero, Value.trunc, Size.mask, wordMask]
  by_cases small : count.toNat < flight.toNat
  · have ge : ¬flight.toNat < count.toNat := by omega
    simp [small, ge]
  · by_cases equal : count = flight
    · subst flight
      simp
    · have unequal : count.toNat ≠ flight.toNat := fun same => equal (BitVec.eq_of_toNat_eq same)
      have large : flight.toNat < count.toNat := by omega
      have subNonzero : count - flight ≠ 0#64 := by
        intro zero
        apply equal
        have eq := congrArg (fun a => a + flight) zero
        simpa [BitVec.sub_add_cancel] using eq
      simp [small, large, subNonzero]


end Libp2p.PruneTo.X86_64
