import Proofs.StreamQueueX86_64Memory
import Proofs.StreamOpenX86_64Calls
import Proofs.StreamOpenWords
import Proofs.StreamOpenX86_64Segments
import Models.StreamOpenX86_64Contract
namespace Libp2p.StreamOpen.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

theorem loaded {n : Mem} (e : Boundary r b s q) (h : Stable (owned s q) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩




theorem chain {P : Val → Prop} {o : Mem} (x : Stable P m n) (y : Stable P n o) : Stable P m o :=
  fun a h => (y a h).trans (x a h)

theorem sub {p a : Word} {n w : Nat} (i : Nat) (hi : i+n ≤ w)
    (h : Region (p+word i) n a) : Region p w a := by
  obtain ⟨j,hj,rfl⟩ := h
  exact ⟨i+j,by omega,by simp only [word,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem wrote {P : Val → Prop} (st : Stable P m n) {p v : Word}
    (fit : ∀ a, Region p 8 a → P a) : Stable P m (write n p v) := st.word fit
theorem stored (m : Mem) (p v : Word) : read (write m p v) p = v := readStored _ _ _

theorem low (s : Cpu) : Stable (localBytes s) s.mem (write s.mem (frame s+32) (ptr s)) :=
  (self _ _).word (fun _ h => sub 32 (by decide) h)
theorem inputsAll (s : Cpu) : Stable (localBytes s) s.mem (inputs s) :=
  wrote (low s) (p:=frame s+40) (v:=arg s) (fun _ h => sub 40 (by decide) h)
theorem savedAll (s : Cpu) : Stable (localBytes s) s.mem (saved s) :=
  wrote (inputsAll s) (p:=frame s+48) (v:=out s) (fun _ h => sub 48 (by decide) h)
theorem localImage (e : Boundary r b s q) (st : Stable (localBytes s) s.mem m) : ImageLoaded b m :=
  loaded e (weaken st (fun _ h => .inl (.inl h)))

def Rest (s : Cpu) (q : Request) (x : Word) :=
  Region (frame s+64) 168 x ∨ Region (link s) 8 x ∨ edits s q x

theorem restOwned {a : Word} (h : Rest s q a) : owned s q a := by
  rcases h with d|l|g
  · exact .inl (.inl (sub 64 (by decide) d))
  · exact .inl (.inr l)
  · exact .inr g

theorem allChanges (h : Stable (Rest s q) (saved s) m) : Stable (owned s q) s.mem m :=
  chain (weaken (savedAll s) (fun _ d => .inl (.inl d))) (weaken h (fun _ d => restOwned d))

theorem headerRead (e : Boundary r b s q) (st : Stable (Rest s q) (saved s) m)
    (i : Nat) (hi : i+8 ≤ 40) :
    read m (arg s+word i) = read s.mem (arg s+word i) := by
  exact (allChanges st).read (fun _ h z => (e.separate _ z).2.1 (sub i hi h))

theorem separateEdits (e : Boundary r b s q) {x : Word} (h : localBytes s x) : ¬edits s q x := by
  have k : scratch s x := .inl h
  rintro (g|g|g)
  · exact e.stackApart x k g
  · exact (e.outputSeparate x g).2.1 k
  · exact (e.privateStack x g).1 k

theorem stackKeep (e : Boundary r b s q) (h : Stable (Rest s q) (saved s) m)
    (i : Nat) (hi : i+8 ≤ 64) :
    read m (frame s+word i) = read (saved s) (frame s+word i) := by
  apply h.read
  rintro a ha
  have separate := separateEdits e (sub i (by omega) ha)
  obtain ⟨j,hj,rfl⟩ := ha
  rintro (⟨k,hk,eq⟩|⟨k,hk,eq⟩|g)
  · unfold word at eq; bv_omega
  · unfold link word at eq; bv_omega
  · exact separate g

theorem readLater {a : Word} (i j : Nat) (hi : i+8 ≤ j) (hj : j ≤ 72) (v : Word) :
    read (write m (a+word j) v) (a+word i) = read m (a+word i) := by
  have change : Stable (Region (a+word j) 8) m (write m (a+word j) v) :=
    (self _ _).word (fun _ w => w)
  apply change.read
  rintro _ ⟨k,hk,rfl⟩ ⟨l,hl,eq⟩
  unfold word at eq; bv_omega

theorem keep32 (e : Boundary r b s q) (h : Stable (Rest s q) (saved s) m) :
    read m (frame s+32) = ptr s := by
  have g := stackKeep e h 32 (by decide)
  have g := g.trans (readLater (a:=frame s) (m:=(inputs s)) 32 48 (by decide) (by decide) (out s))
  have g := g.trans (readLater (a:=frame s) (m:=(write s.mem (frame s+32) (ptr s))) 32 40 (by decide) (by decide) (arg s))
  exact g.trans (stored s.mem (frame s+32) (ptr s))

theorem keep40 (e : Boundary r b s q) (h : Stable (Rest s q) (saved s) m) :
    read m (frame s+40) = arg s := by
  have g := stackKeep e h 40 (by decide)
  have g := g.trans (readLater (a:=frame s) (m:=(inputs s)) 40 48 (by decide) (by decide) (out s))
  exact g.trans (stored (write s.mem (frame s+32) (ptr s)) (frame s+40) (arg s))

theorem keep48 (e : Boundary r b s q) (h : Stable (Rest s q) (saved s) m) :
    read m (frame s+48) = out s := by
  have g := stackKeep e h 48 (by decide)
  exact g.trans (stored (inputs s) (frame s+48) (out s))

structure Live (s t : Cpu) (atPC : Word) : Prop where
  pc : t.rip = atPC
  running : t.ms = none
  sp : t.regs.rsp = frame s
  regs : Kept s t



theorem readFixed (e : Boundary r b s q) (i : Nat) (hi : i+8 ≤ q.extent)
    (h : Stable (localBytes s) s.mem m) :
    read m (ptr s+word i) = read s.mem (ptr s+word i) := by
  exact h.read (fun _ a g => (e.stackApart _ (.inl g)) (sub i hi a))



end Libp2p.StreamOpen.X86_64
