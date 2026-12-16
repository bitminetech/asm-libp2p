import Proofs.GossipOutReadyX86_64Segments
import Proofs.GSSendSubX86_64Equal
import Proofs.HeapFreeX86_64Memory
import Proofs.OnStreamCloseX86_64Ready
namespace Libp2p.GossipOutReady.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Entry} {xs : List Entry}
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

theorem freshWord {m : Mem} {x y : Word} (v : Word)
    (sep : ∀ a, AtByte x 8 a → ¬AtByte y 8 a) :
    peek (poke m y v) x = peek m x :=
  kept (changed (unchanged m (AtByte y 8)) y v (fun _ h => h)) sep

theorem stackRange {x : Word} {j : Nat} (ok : j+8 ≤ 128)
    (h : AtByte (frame s+word j) 8 x) : Region (frame s) 128 x :=
  asRegion.mp (subrange j ok h)
def AtPC (s t : Cpu) (loc : Word) (m : Mem) :=
  t.rip = loc ∧ t.ms = none ∧ Kept s t ∧ t.regs.rsp = slot s ∧ t.mem = m


theorem apart {p a : Word} {i j : Nat} (hi : i+8 ≤ 128) (hj : j+8 ≤ 128)
    (diff : i+8 ≤ j ∨ j+8 ≤ i) (h : AtByte (p+word i) 8 a) : ¬AtByte (p+word j) 8 a := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := h
  rintro ⟨⟨y,hy⟩,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega



theorem packed (h : Stable (owned s q) s.mem m) (i : Nat) (v : Word) (ok : i+8 ≤ 128) :
    Stable (owned s q) s.mem (poke m (frame s+word i) v) :=
  changed h _ _ (fun _ hx => .inl (stackRange ok hx))


theorem stacked (s : Cpu) (q : Request) : Stable (owned s q) s.mem (spills s) :=
  packed (packed (unchanged _ _) 8 s.regs.rdi (by decide)) 16 s.regs.rsi (by decide)
theorem peek_other {i j : Nat} (s : Cpu) (m : Mem) (v : Word)
    (hi : i+8 ≤ 128) (hj : j+8 ≤ 128) (diff : i+8 ≤ j ∨ j+8 ≤ i) :
    peek (poke m (frame s+word j) v) (frame s+word i) = peek m (frame s+word i) :=
  freshWord v (fun _ h => apart hi hj diff h)

theorem peek_self (s : Cpu) (m : Mem) (i : Nat) (v : Word) :
    peek (poke m (frame s+word i) v) (frame s+word i) = v :=
  readStored _ _ _

structure Saved (s : Cpu) (q : Request) (m : Mem) : Prop where
  stable : Stable (owned s q) s.mem m

  state : peek m (frame s+word 8) = s.regs.rdi
  request : peek m (frame s+word 16) = s.regs.rsi

theorem initialSaved (s : Cpu) (q : Request) : Saved s q (spills s) := by
  change Saved s q (poke (poke s.mem (frame s+word 8) s.regs.rdi) (frame s+word 16) s.regs.rsi)
  refine ⟨stacked _ _,?_,?_⟩
  all_goals simp (disch := decide) only [peek_self,peek_other]

def prepared (s : Cpu) (a : Word) (x : Entry) (xs : List Entry) (m : Mem) :=
  poke (poke (poke (poke (poke (poke (poke m (frame s+word 96) a) (frame s+word 24) (a+456)) (frame s+word 32) (word xs.length)) (frame s+word 88) (word x.sub.push.peer)) (frame s+word 104) 1) (frame s+word 112) (GSSendSub.flag (GSSendSub.wants x.sub))) (frame s+word 120) (GSSendSub.flag (GSSendSub.sends x.sub))

theorem savedPrepare (z : Saved s q m) (a : Word) (x : Entry) (xs : List Entry) :
    Saved s q (prepared s a x xs m) ∧
      peek (prepared s a x xs m) (frame s+word 24) = a+456 ∧
      peek (prepared s a x xs m) (frame s+word 32) = word xs.length := by
  have d := packed z.stable 96 a (by decide)
  have d := packed d 24 (a+456) (by decide)
  have d := packed d 32 (word xs.length) (by decide)
  have d := packed d 88 (word x.sub.push.peer) (by decide)
  have d := packed d 104 1 (by decide)
  have d := packed d 112 (GSSendSub.flag (GSSendSub.wants x.sub)) (by decide)
  have d := packed d 120 (GSSendSub.flag (GSSendSub.sends x.sub)) (by decide)
  refine ⟨⟨d,?_,?_⟩,?_,?_⟩
  all_goals simp (disch := decide) only [prepared,peek_self,peek_other,z.state,z.request]

theorem readRequest (e : Boundary r b s q) (h : Stable (owned s q) s.mem m)
    (i : Nat) (hi : i+8 ≤ 40) : peek m (s.regs.rsi+word i) = peek s.mem (s.regs.rsi+word i) :=
  kept h (fun _ z hx => (e.separate _ hx).2.2.2 (asRegion.mp (subrange i hi z)))


theorem savedCall (d : Saved s q n) (b : Word) :
    Saved s q (save b s n) ∧ peek (save b s n) (frame s) = b+188 ∧
    ∀ i : Nat, 8 ≤ i → i+8 ≤ 128 →
      peek (save b s n) (frame s+word i) = peek n (frame s+word i) := by
  have base {y : Word} (hy : AtByte (frame s) 8 y) : AtByte (frame s+word 0) 8 y := by
    simpa [word] using hy
  have stable : Stable (owned s q) s.mem (save b s n) :=
    changed d.stable (frame s) (b+188) (fun _ hy => .inl (stackRange (j:=0) (by decide) (base hy)))
  have other (i : Nat) (lo : 8 ≤ i) (hi : i+8 ≤ 128) :
      peek (save b s n) (frame s+word i) = peek n (frame s+word i) :=
    freshWord (m:=n) (x:=frame s+word i) (y:=frame s) (b+188)
      (fun _ hy hz => apart hi (j:=0) (by decide) (.inr lo) hy (base hz))
  exact ⟨⟨stable,(other 8 (by decide) (by decide)).trans d.state,
    (other 16 (by decide) (by decide)).trans d.request⟩,
    readStored n (frame s) (b+188),other⟩

theorem savedExt (d : Saved s q n) (b : Word) :
    Saved s q (saveExt b s n) ∧ peek (saveExt b s n) (frame s) = b+59 ∧
    ∀ i : Nat, 8 ≤ i → i+8 ≤ 128 →
      peek (saveExt b s n) (frame s+word i) = peek n (frame s+word i) := by
  have base {y : Word} (hy : AtByte (frame s) 8 y) : AtByte (frame s+word 0) 8 y := by
    simpa [word] using hy
  have stable : Stable (owned s q) s.mem (saveExt b s n) :=
    changed d.stable (frame s) (b+59) (fun _ hy => .inl (stackRange (j:=0) (by decide) (base hy)))
  have other (i : Nat) (lo : 8 ≤ i) (hi : i+8 ≤ 128) :
      peek (saveExt b s n) (frame s+word i) = peek n (frame s+word i) :=
    freshWord (m:=n) (x:=frame s+word i) (y:=frame s) (b+59)
      (fun _ hy hz => apart hi (j:=0) (by decide) (.inr lo) hy (base hz))
  exact ⟨⟨stable,(other 8 (by decide) (by decide)).trans d.state,
    (other 16 (by decide) (by decide)).trans d.request⟩,
    readStored n (frame s) (b+59),other⟩

end Libp2p.GossipOutReady.X86_64
