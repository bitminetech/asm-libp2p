import Proofs.SeenExpireX86_64Segments
import Proofs.SeenExpireReference
import Proofs.SeenDropTailX86_64Equal
import Proofs.HeapFreeX86_64Memory
import Proofs.OnStreamCloseX86_64Ready
namespace Libp2p.SeenExpire.X86_64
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

theorem stackRange {x : Word} {j : Nat} (ok : j+8 ≤ 48)
    (h : AtByte (frame s+word j) 8 x) : localBytes s x :=
  asRegion.mp (subrange j ok h)
def AtPC (s t : Cpu) (loc : Word) (m : Mem) :=
  t.rip = loc ∧ t.ms = none ∧ Kept s t ∧ t.regs.rsp = slot s ∧ t.mem = m


def Params (s t : Cpu) :=
  t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧
  t.regs.rdx = s.regs.rdx ∧ t.regs.rcx = s.regs.rcx

theorem spilled (s : Cpu) : Stable (localBytes s) s.mem (spills s) := by
  unfold spills
  simp only [slotEq,BitVec.add_assoc]
  apply changed
  · apply changed
    · apply changed
      · exact changed (unchanged _ _) _ _ (fun _ h => stackRange (j:=8) (by decide) h)
      exact fun _ h => stackRange (j:=16) (by decide) h
    exact fun _ h => stackRange (j:=24) (by decide) h
  exact fun _ h => stackRange (j:=32) (by decide) h

def Saved (s : Cpu) (q : Request) := Stable (edits s q) (spills s)

theorem full (st : Saved s q m) : Stable (owned s q) s.mem m :=
  thenWrite (widen (spilled s) (fun _ z => .inl z)) (widen st (fun _ z => .inr z))

theorem adjusted (st : Saved s q m) (x : Row) :
    Saved s q (prepare write s.regs.rsi x m) := by
  unfold prepare
  exact changed st (s.regs.rsi+8) (word x.del.target.index) (fun _ z => .inr (.inl (asRegion.mp z)))

theorem going (st : Saved s q m) (x : Row) (b : Word) :
    Saved s q (save b s (prepare write s.regs.rsi x m)) := by
  unfold save
  exact changed (adjusted st x) (frame s) (b+110) (fun _ z => .inl (asRegion.mp z))

theorem deleted (st : Saved s q m) (v : SeenDropTail.Valid (dropRequest q.cfg x xs))
    (args : Params s t) (mem : t.mem = save b s (prepare write s.regs.rsi x m))
    (foot : SeenDropTail.X86_64.Footprint t u (dropRequest q.cfg x xs)) :
    Saved s q u.mem := by
  have z := going st x b
  rw [←mem] at z
  refine thenWrite z ?_
  intro a ha
  apply foot
  have slots : x.del.slots = 2*q.cfg.capacity := v.slots
  change ¬(Region t.regs.rcx 8 a ∨ Region t.regs.rdi (4*x.del.slots) a)
  rw [args.1,args.2.2.2,slots]
  exact fun h => ha (.inr (.inr h))

theorem untouched (e : Boundary r b s q) (h : Saved s q m) (i : Nat)
    (lo : 8 ≤ i) (hi : i+8 ≤ 48) :
    peek m (frame s+word i) = peek (spills s) (frame s+word i) := by
  apply kept h
  intro a ha
  obtain ⟨idx,cnt,req,_⟩ := e.reserved a (stackRange hi ha)
  rintro (localWord|target|used|cells)
  · obtain ⟨⟨j,hj⟩,rfl⟩ := ha
    obtain ⟨k,hk,eq⟩ := localWord
    simp only [BitVec.add_assoc,BitVec.add_right_inj] at eq
    unfold word at eq
    bv_omega
  · exact req (asRegion.mp (subrange 8 (by decide) (asRegion.mpr target)))
  · exact cnt used
  · exact idx cells

theorem apart {p a : Word} {i j : Nat} (hi : i+8 ≤ 48) (hj : j+8 ≤ 48)
    (diff : i+8 ≤ j ∨ j+8 ≤ i) (h : AtByte (p+word i) 8 a) : ¬AtByte (p+word j) 8 a := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := h
  rintro ⟨⟨y,hy⟩,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega


end Libp2p.SeenExpire.X86_64
