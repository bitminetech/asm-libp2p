import Proofs.YamuxStreamX86_64Find
namespace Libp2p.YamuxStream.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

theorem skipWrite {a c x : Word} (apart : ∀ y, Region a 8 y → ¬Region c 8 y) :
    read (write m c x) a = read m a := by
  have h : Stable (Region c 8) m (write m c x) := wrote (self _ _) (fun _ d => d)
  exact h.read apart

theorem live_iff {pc : Word} : Live s t pc ↔
    t.rip = pc ∧ t.ms = none ∧ t.regs.rsp = frame s ∧ Kept s t :=
  ⟨fun h => ⟨h.pc,h.running,h.sp,h.regs⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

theorem localOut (e : Boundary r b s q) (j : Nat) (hj : j+8 ≤ 72)
    (y : Word) (h : Region (frame s+word j) 8 y) : ¬Region (out s) 8 y :=
  (e.stackApart _ (.inl (sub j hj h))).2

theorem apartFrame {j k : Nat} (hj : j+8 ≤ 80) (hk : k+8 ≤ 80) (h : j+8 ≤ k ∨ k+8 ≤ j)
    (y : Word) (hy : Region (frame s+word j) 8 y) : ¬Region (frame s+word k) 8 y := by
  obtain ⟨u,hu,rfl⟩ := hy
  rintro ⟨v,hv,eq⟩
  change frame s+word j+word u = frame s+word k+word v at eq
  unfold word at eq; bv_omega


theorem apartLink (s : Cpu) (j : Nat) (hj : j+8 ≤ 72)
    (y : Word) (h : Region (frame s+word j) 8 y) : ¬Region (link s) 8 y := by
  obtain ⟨u,hu,rfl⟩ := h
  rintro ⟨v,hv,eq⟩
  unfold word link at eq; bv_omega

theorem valueFound (b : Word) (s : Cpu) (q : Request) :
    read (found b s q) (out s) = lookup q q.side :=
  stored _ _ _

theorem sideFound (e : Boundary r b s q) :
    read (found b s q) (frame s+40) = q.side := by
  unfold found initial prepared ticket queried connected
  refine Eq.trans (skipWrite (localOut e 40 (by decide))) ?_
  refine Eq.trans (skipWrite (apartLink s 40 (by decide))) ?_
  exact stored _ _ _

theorem connFound (e : Boundary r b s q) :
    read (found b s q) (frame s+48) = ptr s+conn q := by
  unfold found initial prepared ticket queried connected
  refine Eq.trans (skipWrite (localOut e 48 (by decide))) ?_
  refine Eq.trans (skipWrite (apartLink s 48 (by decide))) ?_
  refine Eq.trans (skipWrite (apartFrame (s:=s) (j:=48) (k:=40) (by decide) (by decide) (by decide))) ?_
  refine Eq.trans (skipWrite (apartFrame (s:=s) (j:=48) (k:=32) (by decide) (by decide) (by decide))) ?_
  refine Eq.trans (skipWrite (apartFrame (s:=s) (j:=48) (k:=24) (by decide) (by decide) (by decide))) ?_
  exact stored _ _ _

theorem wireFound (e : Boundary r b s q) :
    read (found b s q) (frame s+32) = q.stream.wire := by
  unfold found initial prepared ticket queried connected
  refine Eq.trans (skipWrite (localOut e 32 (by decide))) ?_
  refine Eq.trans (skipWrite (apartLink s 32 (by decide))) ?_
  refine Eq.trans (skipWrite (apartFrame (s:=s) (j:=32) (k:=40) (by decide) (by decide) (by decide))) ?_
  exact stored _ _ _

theorem stateFound (e : Boundary r b s q) (j : Nat) (hj : j+8 ≤ 1680) :
    read (found b s q) (ptr s+conn q+word j) = read s.mem (ptr s+conn q+word j) := by
  obtain ⟨lo,hi⟩ := ownerRange e.valid
  have h : (conn q).toNat+j+8 ≤ q.stream.streams.offset := by omega
  rw [show ptr s+conn q+word j = ptr s+word ((conn q).toNat+j) by
    simp [word,BitVec.ofNat_add,BitVec.add_assoc]]
  unfold found initial
  refine Eq.trans (skipWrite (fun y h' => e.buffers y (sub _ (fixed e.valid h) h'))) ?_
  refine Eq.trans (skipWrite ?_) (readFixed e _ h (pre4 s q))
  exact fun y h' g => (e.stackApart y (.inr (.inl g))).1 (sub _ (fixed e.valid h) h')

end Libp2p.YamuxStream.X86_64
