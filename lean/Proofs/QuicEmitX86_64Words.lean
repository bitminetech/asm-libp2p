import Proofs.QuicEmitX86_64Flags
namespace Libp2p.QuicEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.X86_64 (Stable readStored)
open StreamQueue.X86_64 (weaken self)

variable {r : Rights} {b : Word} {s t u : Cpu} {q : Request} {initial : Cursor}
  {m n : Mem} {rs : List Record} {z : Spot} {P : Word → Prop}


theorem stateSkip (e : Boundary r b s q initial) (m : Mem) (v : Word) (i j : Nat) (hi : Fits q i) (hj : j+8 ≤ 120) :
    read (write m (frame s+word j) v) (ptr s+word i) = read m (ptr s+word i) :=
  readState e (privateOf (stackStore s j hj) m v) i hi

theorem stackSkip (e : Boundary r b s q initial) (m : Mem) (v : Word) (i j : Nat) (hi : i+8 ≤ 120) (hj : Fits q j) :
    read (write m (ptr s+word j) v) (frame s+word i) = read m (frame s+word i) := by
  have h : Stable (data s q) m (write m (ptr s+word j) v) :=
    (self _ _).word (fun _ x => .inl (sub j hj.2 x))
  exact readAside (sameCells h) (fun _ l => e.stackApart _ (stackStore s i hi _ l))

theorem stateOther (e : Boundary r b s q initial) (m : Mem) (v : Word) (i j : Nat)
    (hi : Fits q i) (hj : Fits q j) (sep : i+8 ≤ j ∨ j+8 ≤ i) :
    read (write m (ptr s+word j) v) (ptr s+word i) = read m (ptr s+word i) := by
  have h : Stable (Region (ptr s+word j) 8) m (write m (ptr s+word j) v) :=
    (self _ _).word (fun _ x => x)
  apply readAside (sameCells h)
  rintro x ⟨k,hk,rfl⟩ ⟨l,hl,eq⟩
  simp only [word,BitVec.add_assoc,BitVec.add_right_inj] at eq
  have := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at this
  have := e.stateSpan
  unfold Fits at *
  omega

theorem apartHead {c : Cursor} (v : Ready q c) (j : Nat) :
    q.slot+88+8 ≤ q.events+(c.pos+j) := by
  have inside := q.pick.inside
  have cap := v.table
  unfold Request.slot Slot.recordOffset
  rw [q.pick.stream]
  change _ + _ * 368 + 88 + 8 ≤ _
  omega

theorem starting (e : Boundary r b s q initial) :
    read (spills s) (arg s) = q.conn ∧ read (spills s) (arg s+8) = word q.slot ∧
    read (spills s) ((buffers s).stream q+24) = initial.flags ∧
    read (spills s) ((buffers s).stream q+16) = q.wire := by
  have h := sameCells (spilled s)
  have start := e.view.original
  have safe (k : Nat) (hk : k+8 ≤ 16) :
      read (spills s) (arg s+word k) = read s.mem (arg s+word k) :=
    readAside h (fun a l g => e.inputApart _ (.inl g) (sub k hk l))
  have zero := safe 0 (by decide)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at zero
  refine ⟨zero.trans start.conn,(safe 8 (by decide)).trans start.slot,?_,?_⟩
  · have f := readState e h _ (streamField q 24 (by decide) (by decide))
    simp only [word,BitVec.ofNat_add,←BitVec.add_assoc] at f
    exact f.trans start.flags
  · have f := readState e h _ (streamField q 16 (by decide) (by decide))
    simp only [word,BitVec.ofNat_add,←BitVec.add_assoc] at f
    exact f.trans start.wire

theorem linkNested (s : Cpu) : ∀ a, Region (link s) 8 a → nested s a := by
  intro a h
  have eq : link s = frame s-88+word 80 := by unfold link word; bv_omega
  rw [eq] at h
  exact sub 80 (by decide : 80+8 ≤ 88) h

theorem linkSkip (s : Cpu) (m : Mem) (v : Word) (i : Nat) (hi : i+8 ≤ 120) :
    read (write m (link s) v) (frame s+word i) = read m (frame s+word i) := by
  apply readAside (privateOf (linkNested s) m v)
  rintro x ⟨j,hj,rfl⟩ ⟨k,hk,eq⟩
  simp only [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_right_inj] at eq
  have := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (-(88 : Word)).toNat = 2^64-88 by decide] at this
  omega

theorem slotSkip (e : Boundary r b s q initial) (m : Mem) (v : Word) (i : Nat) (hi : i+8 ≤ 120) :
    read (write m (dst s) v) (frame s+word i) = read m (frame s+word i) :=
  readAside (privateOf (fun _ x => .inr x : ∀ a, Region (dst s) 8 a → data s q a) m v) (fun _ x => e.stackApart _ (stackStore s i hi _ x))

theorem swapOutput (e : Boundary r b s q initial) (m : Mem) (v f : Word) (i : Nat) (hi : Fits q i) :
    Agree (scratch s) (write (write m (ptr s+word i) f) (dst s) v)
      (write (write m (dst s) v) (ptr s+word i) f) := by
  intro a _
  by_cases ho : Region (dst s) 8 a
  · have h : ¬Region (ptr s+word i) 8 a := fun g => e.outputApart _ (sub i hi.2 g) ho
    rw [show (write (write m (dst s) v) (ptr s+word i) f).read a =
      (write m (dst s) v).read a from IdxFind.X86_64.patchOutside _ _ _ _ h]
    exact ((Agree.word (privateOf (fun _ x => x : ∀ a, Region (ptr s+word i) 8 a → Region (ptr s+word i) 8 a) m f) (dst s) v) a h).symm
  · exact ((Agree.word (privateOf (fun _ x => x : ∀ a, Region (dst s) 8 a → Region (dst s) 8 a) m v) (ptr s+word i) f) a ho).trans
      (IdxFind.X86_64.patchOutside _ _ _ _ ho).symm

theorem removeBase (a b : Word) : a + (b + -a) = b := by bv_omega

theorem eventsFirst (s : Cpu) (q : Request) :
    word q.events + s.regs.rdi = s.regs.rdi + word q.events := BitVec.add_comm _ _
theorem trunc80 (f : Flags) :
    Cc.eval .ne (Flags.sub .d 80#64 80#64 f) = false := by
  rw [OnStreamClose.X86_64.ne32Flag]
  rfl
theorem d3 : Value.trunc .d 3#64 = 3#64 := rfl
theorem d4 : Value.trunc .d 4#64 = 4#64 := rfl
theorem d5 : Value.trunc .d 5#64 = 5#64 := rfl
theorem d24 : Value.trunc .d 24#64 = 24#64 := rfl
theorem d32 : Value.trunc .d 32#64 = 32#64 := rfl
theorem d80 : Value.trunc .d 80#64 = 80#64 := rfl
theorem d16384 : Value.trunc .d 16384#64 = 16384#64 := rfl

end Libp2p.QuicEmit.X86_64
