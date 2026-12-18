import Proofs.StreamQueueX86_64Memory
import Proofs.GSSendIdsX86_64Equal
import Proofs.GSIDontWantWords
import Proofs.GSIDontWantX86_64Segments
import Models.GSIDontWantX86_64Contract
namespace Libp2p.GSIDontWant.X86_64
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

theorem low (s : Cpu) : Stable (localBytes s) s.mem (write s.mem (frame s) (ptr s)) :=
  (self _ _).word (by rintro _ ⟨i,hi,rfl⟩; exact ⟨i,by omega,rfl⟩)
theorem savedAll (s : Cpu) : Stable (localBytes s) s.mem (saved s) :=
  wrote (low s) (p:=frame s+8) (v:=arg s) (fun _ h => sub 8 (by decide) h)
theorem localImage (e : Boundary r b s q) (st : Stable (localBytes s) s.mem m) : ImageLoaded b m :=
  loaded e (weaken st (fun _ h => .inl h))

def Rest (s : Cpu) (q : Request) (x : Word) :=
  Region (frame s+16) 56 x ∨ edits s q x

theorem restOwned {a : Word} (h : Rest s q a) : owned s q a :=
  h.imp_left fun d => sub 16 (by decide) d

theorem allChanges (h : Stable (Rest s q) (saved s) m) : Stable (owned s q) s.mem m :=
  chain (weaken (savedAll s) (fun _ d => .inl d)) (weaken h (fun _ d => restOwned d))

theorem headerRead (e : Boundary r b s q) (st : Stable (Rest s q) (saved s) m)
    (i : Nat) (hi : i+8 ≤ 48) :
    read m (arg s+word i) = read s.mem (arg s+word i) := by
  exact (allChanges st).read (fun _ h z => (e.separate _ z).2.1 (sub i hi h))

theorem stackKeep (e : Boundary r b s q) (h : Stable (Rest s q) (saved s) m)
    (i : Nat) (hi : i+8 ≤ 16) :
    read m (frame s+word i) = read (saved s) (frame s+word i) := by
  apply h.read
  rintro a ha
  have separate := e.reserved _ (sub i (by omega) ha)
  obtain ⟨j,hj,rfl⟩ := ha
  rintro (⟨k,hk,eq⟩|g)
  · unfold word at eq; bv_omega
  · exact separate g

theorem readLater {a : Word} (i j : Nat) (hi : i+8 ≤ j) (hj : j ≤ 72) (v : Word) :
    read (write m (a+word j) v) (a+word i) = read m (a+word i) := by
  have change : Stable (Region (a+word j) 8) m (write m (a+word j) v) :=
    (self _ _).word (fun _ w => w)
  apply change.read
  rintro _ ⟨k,hk,rfl⟩ ⟨l,hl,eq⟩
  unfold word at eq; bv_omega

theorem keep0 (e : Boundary r b s q) (h : Stable (Rest s q) (saved s) m) :
    read m (frame s) = ptr s := by
  have g := stackKeep e h 0 (by decide)
  have k := g.trans (readLater (a:=frame s) (m:=write s.mem (frame s) (ptr s)) 0 8
    (by decide) (by decide) (arg s))
  simp only [show word 0 = 0#64 from rfl,BitVec.add_zero] at k
  exact k.trans (stored _ _ _)
theorem keep8 (e : Boundary r b s q) (h : Stable (Rest s q) (saved s) m) :
    read m (frame s+8) = arg s :=
  (stackKeep e h 8 (by decide)).trans (stored _ _ _)

structure Live (s t : Cpu) (atPC : Word) : Prop where
  pc : t.rip = atPC
  running : t.ms = none
  sp : t.regs.rsp = frame s
  regs : Kept s t



theorem readFixed (e : Boundary r b s q) (i : Nat) (hi : i+8 ≤ q.size)
    (h : Stable (localBytes s) s.mem m) :
    read m (ptr s+word i) = read s.mem (ptr s+word i) := by
  exact h.read (fun _ a g => (e.stackApart _ g) (sub i hi a))



end Libp2p.GSIDontWant.X86_64
