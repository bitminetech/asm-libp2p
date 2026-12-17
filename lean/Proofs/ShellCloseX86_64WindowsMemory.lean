import Models.ShellCloseX86_64WindowsTrace
import Proofs.ShellCloseBounds
import Proofs.PeerEvictX86_64Memory
import Proofs.ShellCloseX86_64WindowsSegments
namespace Libp2p.ShellClose.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


theorem loaded {n : Mem} (e : Boundary r b s) (h : Stable (owned s) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩



theorem retStable (e : Boundary r b s) (h : Stable (owned s) s.mem m) :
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

theorem execute {xs : List (Fin 42)} {es : List Observation} {post : Cpu → Prop}
    (e : Boundary r b s) (h : Located b v xs ∧ trace v xs = es ∧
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

def store : Write Mem := (fun m => Mem.writeSize m .q)

theorem storeFit {p v : Word} (h : Stable (output s) m n)
    (sub : Fits (context s) (size s).toNat p 8) :
    Stable (output s) m (store n p v) := by
  obtain ⟨j,hj,rfl⟩ := sub
  exact h.word (fun _ hit => slice hj hit)

theorem access {p : Word} (e : Boundary r b s)
    (sub : Fits (context s) (size s).toNat p 8) :
    r.write p 8 := by
  obtain ⟨j,hj,rfl⟩ := sub

  exact e.write j hj

theorem expand (h : Stable (output s) m n) : Stable (owned s) m n :=
  widen h (fun _ h => Or.inr h)
theorem localOnly (h : Stable (body s) m n) : Stable (owned s) m n :=
  widen h (fun _ h => Or.inl (Or.inl h))

def StateAt (b : Word) (s : Cpu) (off : Nat) (m : Mem) (u : Cpu) :=
  u.rip = b+word off ∧ u.ms = none ∧ u.regs.rsp = frame s ∧ Kept s u ∧ u.mem = m

def cursor (n : Nat) (p d : Word) (u : Cpu) :=
  u.regs.rsi = p ∧ u.regs.rcx = word n ∧ u.regs.rdx = d

def agrees (s : Cpu) (expected actual : Mem) :=
  ∀ x, ¬stack s x → actual.read x = expected.read x

def saved (s : Cpu) (m : Mem) :=
  m.readSize .q (frame s+32) = context s

structure Good (s : Cpu) (expected m : Mem) : Prop where
  stable : Stable (owned s) s.mem m
  same : agrees s expected m
  save : saved s m

theorem readAccess {p : Word} (e : Boundary r b s)
    (sub : Fits (context s) (size s).toNat p 8) :
    r.read p 8 := by
  obtain ⟨j,hj,rfl⟩ := sub
  exact e.read j hj

theorem separateBody (e : Boundary r b s) {p : Word} (fit : Fits (context s) (size s).toNat p 8) :
    ∀ x, Region p 8 x → ¬stack s x := by
  obtain ⟨k,hk,rfl⟩ := fit
  exact fun x hx h => e.stackFree _ h (slice hk hx)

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

theorem agrees.word {p v : Word} (h : agrees s m n) : agrees s (store m p v) (store n p v) :=
  fun x hx => sameWord (h x hx) p v 8

theorem saved.same (e : Boundary r b s) (h : saved s m) (st : Stable (output s) m n) : saved s n := by
  have eq {p : Word} (disk : ∀ x, Region p 8 x → body s x) :
      n.readSize .q p = m.readSize .q p :=
    fixed st (fun _ hx => e.stackFree _ (Or.inl (disk _ hx)))
  have shift : frame s+32 = link s+word 40 := by
    simp [link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  unfold saved at *
  rw [shift] at h ⊢
  rw [eq (fun _ hx => slice (k:=40) (by decide) hx)]
  exact h

theorem Good.word {p v : Word} (e : Boundary r b s) (h : Good s m n)
    (fit : Fits (context s) (size s).toNat p 8) :
    Good s (store m p v) (store n p v) := by
  have start : Stable (output s) n n := fun _ _ => rfl
  have update := storeFit (v:=v) start fit
  exact ⟨thenWrite h.stable (expand update),h.same.word,h.save.same e update⟩

end Libp2p.ShellClose.X86_64.Windows
