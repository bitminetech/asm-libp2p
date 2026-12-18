import Models.ShellFlushX86_64MacOSTrace
import Proofs.PeerEvictX86_64Memory
import Proofs.ShellFlushX86_64MacOSSegments
namespace Libp2p.ShellFlush.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {τ : Word} {q : ShellConnEvent.Request} {l : ShellDrop.Lease}

theorem loaded {n : Mem} (e : Boundary r τ b s q l) (h : Stable (owned τ s q) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩



theorem retStable (e : Boundary r τ b s q l) (h : Stable (owned τ s q) s.mem m) :
    m.readSize .q s.regs.rsp = ret s :=
  h.read (fun _ here hit => (e.separate _ hit).2 here)


open SeenFind (subrange)
open PeerEvict.X86_64 (asRegion)

theorem widen {P Q : Word → Prop} (h : Stable P m n) (sub : ∀ a, P a → Q a) : Stable Q m n :=
  fun p hp => h p fun d => hp (sub _ d)

theorem thenWrite {P : Word → Prop} {o : Mem} (h : Stable P m n) (g : Stable P n o) : Stable P m o :=
  fun p hp => (g p hp).trans (h p hp)
theorem combine (x : Kept s u) (y : Kept u v) : Kept s v := by
  obtain ⟨a,b,c,d,f,g,h,i,j⟩ := x
  obtain ⟨a',b',c',d',f',g',h',i',j'⟩ := y
  exact ⟨a'.trans a,b'.trans b,c'.trans c,d'.trans d,f'.trans f,g'.trans g,h'.trans h,i'.trans i,j'.trans j⟩


theorem slice {p x : Word} {k n c : Nat} (size : k+n ≤ c)
    (h : Region (p+word k) n x) : Region p c x :=
  asRegion.mp (subrange k size (asRegion.mpr h))

theorem fixed {P : Word → Prop} (h : Stable P m n) {p : Word}
    (sub : ∀ x, Region p 8 x → ¬P x) : n.readSize .q p = m.readSize .q p :=
  h.read sub

theorem execute {xs : List (Fin 84)} {es : List Observation} {post : Cpu → Prop}
    (e : Boundary r τ b s q l) (h : Located b v xs ∧ trace v xs = es ∧
      (∀ x ∈ es, permits r x) ∧ post (roll v xs)) :
    ∃ u, Single r b v es u ∧ post u := by
  obtain ⟨l,tr,ok,o⟩ := h
  subst es
  have g := l.run e.code ok
  exact ⟨_,⟨g,fun _ other => segment_unique other g rfl⟩,o⟩


theorem singleAppend {xs ys : List Observation}
    (h : Single r b s xs u) (g : Single r b u ys v) : Single r b s (xs ++ ys) v := by
  have append {p q : Cpu} {xs ys} (first : Segment r b p xs q) (next : Segment r b q ys v) :
      Segment r b p (xs ++ ys) v := by
    induction first with
    | stop => exact next
    | next i pc live fetch grant exec rest ih => exact .next i pc live fetch grant exec (ih next)
  have both := append h.1 g.1
  exact ⟨both,fun _ y => segment_unique y both rfl⟩

def store : Mem → Word → Word → Mem := (fun m => Mem.writeSize m .q)
def StateAt (b : Word) (s : Cpu) (off : Nat) (m : Mem) (u : Cpu) :=
  u.rip = b+word off ∧ u.ms = none ∧ u.regs.rsp = frame s ∧ Held s u ∧ u.mem = m

def cursor (s : Cpu) (n d e : Word) (u : Cpu) :=
  u.regs.rbx = context s ∧
  u.regs.rbp = events s ∧
  u.regs.r12 = n ∧
  u.regs.r13 = d ∧
  u.regs.r14 = e

def agrees (τ : Word) (s : Cpu) (expected actual : Mem) :=
  ∀ x, ¬temporary τ s x → actual.read x = expected.read x

theorem sameWord {x : Word} (eq : n.read x = m.read x) (p v : Word) (k : Nat) :
    (n.writeN p v k).read x = (m.writeN p v k).read x := by
  induction k generalizing p v n m with
  | zero => exact eq
  | succ k ih =>
    simp only [Mem.writeN]
    apply ih
    by_cases hp : x = p
    · subst p
      simp
    · simp [Mem.read_write_ne _ _ _ _ hp,eq]

theorem agrees.word {p v : Word} (h : agrees τ s m n) : agrees τ s (store m p v) (store n p v) :=
  fun x hx => sameWord (h x hx) p v 8

theorem unchanged {p q v : Word} (sep : ∀ a, Region p 8 a → ¬Region q 8 a) :
    (m.writeSize .q q v).readSize .q p = m.readSize .q p := by
  have st : Stable (Region q 8) m m := fun _ _ => rfl
  exact fixed (st.word (fun _ h => h)) sep

theorem apart {a p : Word} {i j : Nat} (hi : i+8 ≤ 256) (hj : j+8 ≤ 256)
    (gap : i+8 ≤ j ∨ j+8 ≤ i) (h : Region (p+word i) 8 a) : ¬Region (p+word j) 8 a := by
  obtain ⟨x,hx,rfl⟩ := h
  rintro ⟨y,hy,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega

theorem skipWord (p : Word) (i j : Nat) (hi : i+8 ≤ 256) (hj : j+8 ≤ 256)
    (gap : i+8 ≤ j ∨ j+8 ≤ i) (m : Mem) (v : Word) :
    (m.writeSize .q (p+word j) v).readSize .q (p+word i) = m.readSize .q (p+word i) :=
  unchanged (fun _ hit => apart hi hj gap hit)

theorem fullMask (v : Word) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

theorem reflStable (P : Word → Prop) (m : Mem) : Stable P m m :=
  fun _ _ => rfl

theorem localOnly (h : Stable (temporary τ s) m n) : Stable (owned τ s q) m n :=
  widen h (fun _ hit => Or.inl hit)

theorem stackSlot (s : Cpu) (j : Nat) (hj : j+8 ≤ 152) :
    ∀ x, Region (frame s+word j) 8 x → temporary τ s x := by
  intro x h
  have addr : frame s+word j = low s + word (56+j) := by
    simp [low,word,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.sub_add_cancel]
  rw [addr] at h
  left
  exact slice (by omega : 56+j+8 ≤ 208) h

theorem aligned (e : Boundary r τ b s q l) : (frame s).toNat%16 = 0 := by
  have := e.stackAlignment
  have := e.stackExtent
  simp only [frame,BitVec.toNat_sub,show (152 : Word).toNat = 152 by decide]
  omega

def saved (s : Cpu) (m : Mem) :=
  m.readSize .q (frame s+word 144) = s.regs.rbx ∧
  m.readSize .q (frame s+word 136) = s.regs.rbp ∧
  m.readSize .q (frame s+word 128) = s.regs.r12 ∧
  m.readSize .q (frame s+word 120) = s.regs.r13 ∧
  m.readSize .q (frame s+word 112) = s.regs.r14 ∧
  m.readSize .q (frame s+word 104) = s.regs.r15

structure Good (τ : Word) (s : Cpu) (q : ShellConnEvent.Request) (expected m : Mem) : Prop where
  stable : Stable (owned τ s q) s.mem m
  same : agrees τ s expected m
  save : saved s m

theorem localRead (e : Boundary r τ b s q l) (h : Stable (temporary τ s) s.mem m)
    (j : Nat) (hj : j+8 ≤ 32) :
    m.readSize .q (context s+word j) = s.mem.readSize .q (context s+word j) :=
  fixed h (fun _ hit temp => e.stackFree _ temp (.inl (slice (by omega : j+8 ≤ 32+used s) hit)))

theorem headerRead (e : Boundary r τ b s q l) (h : Stable (temporary τ s) s.mem m)
    (j : Nat) (hj : j+8 ≤ 24) :
    m.readSize .q (events s+word j) = s.mem.readSize .q (events s+word j) := by
  have := e.valid.header
  have high := e.valid.within
  unfold ShellConnEvent.Request.cursor at high
  exact fixed h (fun _ hit temp => e.stackFree _ temp (.inr (slice (by omega : j+8 ≤ q.extent) hit)))

end Libp2p.ShellFlush.X86_64.MacOS
