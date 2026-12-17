import Models.ShellInitX86_64WindowsTrace
import Proofs.ShellInitBounds
import Proofs.PeerEvictX86_64Memory
import Proofs.ShellInitX86_64WindowsSegments
namespace Libp2p.ShellInit.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}
open ShellLayout (Params valid rounded stride pollOffset entriesOffset)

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

theorem execute {xs : List (Fin 43)} {es : List Observation} {post : Cpu → Prop}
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

def cursor (s : Cpu) (n : Nat) (p : Word) (u : Cpu) :=
  u.regs.rdi = context s ∧ u.regs.rdx = noneSocket ∧ u.regs.rsi = p ∧ u.regs.rcx = word n

def SlotInv (b : Word) (s : Cpu) (old : Mem) (n : Nat) (m : Mem) (p : Word) (u : Cpu) :=
  StateAt b s 61 m u ∧ Stable (output s) old m ∧ cursor s n p u
def SlotDone (b : Word) (s : Cpu) (old m : Mem) (u : Cpu) :=
  StateAt b s 74 m u ∧ Stable (output s) old m ∧
  u.regs.rdi = context s ∧ u.regs.rdx = noneSocket

def RecordInv (b : Word) (s : Cpu) (old : Mem) (n : Nat) (m : Mem) (p : Word) (u : Cpu) :=
  StateAt b s 132 m u ∧ Stable (output s) old m ∧ cursor s n p u ∧
  u.regs.r9 = stride (params s) ∧ u.regs.rax = 0
def RecordDone (b : Word) (s : Cpu) (old m : Mem) (u : Cpu) :=
  StateAt b s 152 m u ∧ Stable (output s) old m ∧ u.regs.rdi = context s ∧ u.regs.rax = 0

end Libp2p.ShellInit.X86_64.Windows
