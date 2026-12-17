import Proofs.ShellClockX86_64WindowsSegments
import Models.ShellClockX86_64WindowsBoundary
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.ShellClock.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem} {q : Samples}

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
  h.read (fun _ here hit => (e.separate _ hit).2.1 here)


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

theorem disjoint {x p : Word} {j n k l : Nat} (hj : j+n ≤ 56) (hk : k+l ≤ 56)
    (apart : j+n ≤ k ∨ k+l ≤ j) (hx : Region (p+word j) n x) :
    ¬Region (p+word k) l x := by
  obtain ⟨⟨r,hr⟩,rfl⟩ := asRegion.mpr hx
  intro h
  obtain ⟨⟨t,ht⟩,eq⟩ := asRegion.mpr h
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega

theorem fixed {P : Word → Prop} (h : Stable P m n) {p : Word}
    (sub : ∀ x, Region p 8 x → ¬P x) : n.readSize .q p = m.readSize .q p :=
  h.read sub

theorem afterWrite {x p v : Word} (away : ∀ a, Region x 8 a → ¬Region p 8 a) :
    (m.writeSize .q p v).readSize .q x = m.readSize .q x := by
  have h : Stable (Region p 8) m m := fun _ _ => rfl
  exact fixed (h.word fun _ d => d) away

theorem other {p v : Word} (j k : Nat) (hj : j+8 ≤ 56) (hk : k+8 ≤ 56)
    (apart : j+8 ≤ k ∨ k+8 ≤ j) :
    (m.writeSize .q (p+word k) v).readSize .q (p+word j) = m.readSize .q (p+word j) :=
  afterWrite (fun _ h => disjoint hj hk apart h)

def initial (s : Cpu) := s.mem.writeSize .q (frame s+32) (entry s)
theorem slot (s : Cpu) : link s+word 40 = frame s+32 := by
  simp [link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]
theorem initialOK (s : Cpu) : Stable (body s) s.mem (initial s) := by
  have h : Stable (body s) s.mem s.mem := fun _ _ => rfl
  exact h.word fun _ hp => slice (k:=40) (n:=8) (by decide) (by rw [slot]; exact hp)

def localChange (s : Cpu) (p : Word) := Region (entry s) 56 p ∨ Region (link s) 40 p
def Safe (s : Cpu) (m : Mem) := Stable (localChange s) (initial s) m

theorem beginSafe (s : Cpu) : Safe s (initial s) := fun _ _ => rfl

theorem Safe.st (h : Safe s m) : Stable (owned s) s.mem m :=
  thenWrite (widen (initialOK s) fun _ d => .inl d) (widen h fun _ d => d.elim Or.inr fun ⟨j,hj,r⟩ => .inl ⟨j,by omega,r⟩)

theorem Safe.write (h : Safe s m) (j : Nat) (size : j+8 ≤ 56) (v : Word) :
    Safe s (m.writeSize .q (entry s+word j) v) :=
  Stable.word h fun _ hp => .inl (slice size hp)

theorem Safe.call (h : Safe s m) (v : Word) : Safe s (m.writeSize .q (link s) v) :=
  Stable.word h fun _ ⟨j,hj,r⟩ => .inr ⟨j,by omega,r⟩

theorem Safe.spill (h : Safe s m) (e : Boundary r b s) : m.readSize .q (frame s+32) = entry s := by
  refine (fixed h ?_).trans (readStored _ _ _)
  intro p hp
  rw [← slot] at hp
  rintro (d|d)
  · exact e.stackFree _ (slice (k:=40) (by decide) hp) d
  · exact disjoint (k:=0) (l:=40) (by decide) (by decide) (by decide) hp (by simpa [word] using d)

end Libp2p.ShellClock.X86_64.Windows
