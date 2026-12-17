import Proofs.StreamQueueX86_64Memory
import Proofs.ConnNewX86_64Equal
import Proofs.ConnFreeX86_64Equal
import Proofs.OnAcceptedX86_64View
import Proofs.OnAcceptedX86_64Segments
import Models.OnAcceptedX86_64Contract
namespace Libp2p.OnAccepted.X86_64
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

def Rest (s : Cpu) (q : Request) (a : Val) :=
  Region (link s) 8 a ∨ Region (frame s+24) 48 a ∨
  Region (link s-80) 80 a ∨ Region (ptr s) q.allocation.heap.extent a ∨ Region (out s) q.size a
def SafeStack (s : Cpu) (a : Val) := Region (link s) 8 a ∨ Region (frame s+24) 48 a

theorem innerWord {a : Val} (s : Cpu) (i : Nat) (h : i+8 ≤ 48)
    (ha : Region (frame s+word (24 + i)) 8 a) : Region (frame s+24) 48 a := by
  rw [word,BitVec.ofNat_add,← BitVec.add_assoc] at ha
  exact sub i h ha

theorem wrote {P : Val → Prop} (st : Stable P m n) {p v : Word}
    (fit : ∀ a, Region p 8 a → P a) : Stable P m (write n p v) := st.word fit
theorem stored (m : Mem) (p v : Word) : read (write m p v) p = v := readStored _ _ _

theorem low (s : Cpu) : Stable (localBytes s) s.mem (write s.mem (frame s) (ptr s)) :=
  (self _ _).word (by rintro _ ⟨i,hi,rfl⟩; exact ⟨i,by omega,rfl⟩)
theorem two (s : Cpu) : Stable (localBytes s) s.mem (saved s) :=
  wrote (low s) (p:=frame s+8) (v:=arg s) (fun _ h => sub 8 (by decide) h)
theorem insAll (s : Cpu) : Stable (localBytes s) s.mem (ins s) :=
  wrote (two s) (p:=frame s+16) (v:=out s) (fun _ h => sub 16 (by decide) h)
theorem localImage (e : Boundary r b s q) (st : Stable (localBytes s) s.mem m) : ImageLoaded b m :=
  loaded e (weaken st (fun _ h => .inl (.inl h)))

theorem stackOwned {a : Word} (h : SafeStack s a) : scratch s a := by
  rcases h with h|h
  · exact .inr (.inl h)
  · exact .inl (sub 24 (by decide) h)

theorem restOwned {a : Word} (h : Rest s q a) : owned s q a := by
  rcases h with h|h|h|h
  · exact .inl (.inr (.inl h))
  · exact .inl (stackOwned (.inr h))
  · exact .inl (.inr (.inr h))
  · exact .inr h

theorem allChanges (h : Stable (Rest s q) (ins s) m) : Stable (owned s q) s.mem m :=
  chain (weaken (insAll s) (fun _ d => .inl (.inl d))) (weaken h (fun _ d => restOwned d))

theorem restStack (h : Stable (SafeStack s) (ins s) m) (q : Request) :
    Stable (Rest s q) (ins s) m :=
  weaken h (by rintro a (h|h); exact .inl h; exact .inr (.inl h))

theorem scratchWrites (h : Stable (SafeStack s) (ins s) m) : Stable (scratch s) s.mem m :=
  chain (weaken (insAll s) (fun _ d => .inl d)) (weaken h (fun _ d => stackOwned d))

theorem stackKeep (e : Boundary r b s q) (h : Stable (Rest s q) (ins s) m)
    (i : Nat) (hi : i+8 ≤ 24) :
    read m (frame s+word i) = read (ins s) (frame s+word i) := by
  apply h.read
  rintro a ha
  have separate := e.stackApart _ (.inl (sub i (by omega) ha))
  have apart := e.actionApart _ (.inl (.inl (sub i (by omega) ha)))
  obtain ⟨j,hj,rfl⟩ := ha
  rintro (⟨k,hk,eq⟩|⟨k,hk,eq⟩|⟨k,hk,eq⟩|g|g)
  · unfold link word at eq; bv_omega
  · unfold word at eq; bv_omega
  · unfold link word at eq; bv_omega
  · exact separate g
  · exact apart g

theorem readLater {a : Word} (i j : Nat) (hi : i+8 ≤ j) (hj : j ≤ 72) (v : Word) :
    read (write m (a+word j) v) (a+word i) = read m (a+word i) := by
  have change : Stable (Region (a+word j) 8) m (write m (a+word j) v) :=
    (self _ _).word (fun _ w => w)
  apply change.read
  rintro _ ⟨k,hk,rfl⟩ ⟨l,hl,eq⟩
  unfold word at eq; bv_omega

theorem keep0 (e : Boundary r b s q) (h : Stable (Rest s q) (ins s) m) :
    read m (frame s) = ptr s := by
  have g := (stackKeep e h 0 (by decide)).trans
    (readLater (a:=frame s) (m:=saved s) 0 16 (by decide) (by decide) (out s))
  have k := g.trans (readLater (a:=frame s) (m:=write s.mem (frame s) (ptr s)) 0 8
    (by decide) (by decide) (arg s))
  simp only [show word 0 = 0#64 from rfl,BitVec.add_zero] at k
  exact k.trans (stored _ _ _)
theorem keep8 (e : Boundary r b s q) (h : Stable (Rest s q) (ins s) m) :
    read m (frame s+8) = arg s :=
  ((stackKeep e h 8 (by decide)).trans
    (readLater (a:=frame s) (m:=saved s) 8 16 (by decide) (by decide) (out s))).trans (stored _ _ _)
theorem keep16 (e : Boundary r b s q) (h : Stable (Rest s q) (ins s) m) :
    read m (frame s+16) = out s := (stackKeep e h 16 (by decide)).trans (stored _ _ _)


theorem preparedStack (s : Cpu) (q : Request) : Stable (SafeStack s) (ins s) (prepared s q) :=
  wrote (wrote (self _ _) (p:=frame s+32) (v:=0) (fun _ h => .inr (innerWord s 8 (by decide) h)))
    (p:=frame s+40) (v:=q.allocation.now) (fun _ h => .inr (innerWord s 16 (by decide) h))

theorem preparedOk (s : Cpu) (q : Request) :
    Stable (Rest s q) (ins s) (write (prepared s q) (link s) (b+50)) :=
  restStack (wrote (preparedStack s q) (fun _ h => .inl h)) q

structure Live (s t : Cpu) (atPC : Word) : Prop where
  pc : t.rip = atPC
  running : t.ms = none
  sp : t.regs.rsp = frame s
  regs : Kept s t



end Libp2p.OnAccepted.X86_64
