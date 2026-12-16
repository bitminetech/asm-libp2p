import Proofs.StreamNewRISCV64Test
noncomputable section
namespace Libp2p.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open SeenFind (AtByte)
theorem apart (v : Valid q) {i j : Nat} (a : i+8 ≤ j) (z : j+8 ≤ q.extent)
    (p y : Word) (h : AtByte (p+word i) 8 y) : ¬AtByte (p+word j) 8 y := by
  obtain ⟨⟨k,hk⟩,rfl⟩ := h
  rintro ⟨⟨l,hl⟩,eq⟩
  have := v.cap
  change p+word i+word k = p+word j+word l at eq
  unfold word at eq
  rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_right_inj,←BitVec.ofNat_add,←BitVec.ofNat_add] at eq
  have g := congrArg BitVec.toNat eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at g
  omega

theorem beforeRow (e : Boundary c p s) (nz : slot c.q ≠ 0)
    (i : Nat) (hi : i+8 ≤ c.q.streams.offset) (j : Nat) (al : j%8 = 0) (hj : j+8 ≤ 368) (x : Word) :
    loadWord p (storeWord p t (c.row+word j) x) (c.state+word i) =
    loadWord p t (c.state+word i) := by
  apply preserved e (rowW e nz j al hj) (fun _ g => .inr (.inl (statePart e (fixed e.valid (by omega)) g)))
  rw [rowAddress]
  have := (range e.valid nz).1
  exact apart e.valid (by omega) (rowFit e.valid nz hj) _

theorem slotFixed (e : Boundary c p s) (i : Nat) (hi : i+8 ≤ c.q.streams.offset) :
    loadWord p (checked c p s) (c.state+word i) = loadWord p s (c.state+word i) := by
  have inner : Delta p c.localMem.Contains s (setupMem c p s) := by
    apply Delta.set e _ (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : c.writable (c.frame+56)) (fun _ a => framePart e (i:=56) (by decide) a)
    apply Delta.set e _ (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48)) (fun _ a => framePart e (i:=48) (by decide) a)
    apply Delta.set e _ (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40)) (fun _ a => framePart e (i:=40) (by decide) a)
    exact spillChange e
  have first := readFixed e i (by omega) inner
  apply reserveKeeps (storeWord p) (fun n => loadWord p n (c.state+word i) = loadWord p s (c.state+word i))
    _ first _ _ _ e.valid
  · intro nz
    have h := beforeRow (t:=setupMem c p s) e nz i hi 0 rfl (by decide) (header c.q)
    rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at h
    exact h.trans first
  · intro n m j h _ lim
    rw [tablePayload e.valid] at lim
    exact (beforeRow e n i hi (8 * j) (by omega) (by omega) _).trans h
  · exact fun m h => (preserved e (outputW c)
      (fun _ g => .inr (.inl (statePart e (fixed e.valid (by omega)) g)))
      (fun _ a g => e.separate _ (outputPart e g) (statePart e (fixed e.valid (by omega)) a)) _).trans h

theorem rowRest (e : Boundary c p s) (h : Delta p c.rest (spills c p s) t)
    (nz : slot c.q ≠ 0) (i : Nat) (ha : i%8 = 0) (hi : i+8 ≤ 368) (x : Word) :
    Delta p c.rest (spills c p s) (storeWord p t (c.row+word i) x) :=
  Delta.set e h (rowW e nz i ha hi) (fun _ a => .inr (.inl (rowPart e nz i hi a))) x

theorem frameRead (e : Boundary c p s) :
    loadWord p (checked c p s) (c.frame+40) = word c.q.streams.offset := by
  have here : ∀ x, AtByte (c.frame+40) 8 x → c.owned x :=
    fun _ g => .inl (framePart e (i:=40) (by decide) g)
  have away : ∀ x, AtByte (c.frame+40) 8 x → ¬c.edits x :=
    fun _ g => e.reserved _ (framePart e (i:=40) (by decide) g)
  have init : loadWord p (setupMem c p s) (c.frame+40) = word c.q.streams.offset :=
    (readLater e _ 40 56 (by decide) (by decide) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : c.writable (c.frame+56)) _).trans
      ((readLater e _ 40 48 (by decide) (by decide) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48)) _).trans
        (latest e _ (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40)) _))
  apply reserveKeeps (storeWord p) (fun n => loadWord p n (c.frame+40) = word c.q.streams.offset)
    _ init _ _ _ e.valid
  · exact fun nz => (preserved e (headerW e nz) here
      (fun _ a h => away _ a (.inl (headerPart e nz h))) _).trans init
  · intro nz m i h _ hi
    rw [tablePayload e.valid] at hi
    exact (preserved e (rowW e nz (8 * i) (by omega) (by omega)) here
      (fun _ a g => away _ a (.inl (rowPart e nz _ (by omega) g))) _).trans h
  · exact fun _ h => (preserved e (outputW c) here
      (fun _ a g => away _ a (.inr (outputPart e g))) _).trans h

structure Ready (c : Call) (p : Mapping) (s t : Machine) : Prop where
  rest : Delta p c.rest (spills c p s) t
  start : loadWord p t (c.frame+40) = word c.q.streams.offset
  fixedRead : ∀ i : Nat, i+8 ≤ c.q.streams.offset →
    loadWord p t (c.state+word i) = loadWord p s (c.state+word i)

theorem ready (e : Boundary c p s) : Ready c p s (checked c p s) :=
  ⟨slotRest e,frameRead e,slotFixed e⟩

theorem Ready.putRow (h : Ready c p s t) (e : Boundary c p s)
    (nz : slot c.q ≠ 0) (i : Nat) (ha : i%8 = 0) (hi : i+8 ≤ 368) (x : Word) :
    Ready c p s (storeWord p t (c.row+word i) x) :=
  ⟨rowRest e h.rest nz i ha hi x,
   (preserved e (rowW e nz i ha hi) (fun _ a => .inl (framePart e (i:=40) (by decide) a))
     (fun _ a g => e.reserved _ (framePart e (i:=40) (by decide) a)
       (.inl (rowPart e nz i hi g))) _).trans h.start,
   fun j hj => (beforeRow e nz j hj i ha hi x).trans (h.fixedRead j hj)⟩

theorem Ready.same (h : Ready c p s t) (eq : u.mem = t.mem) : Ready c p s u :=
  ⟨h.rest.same eq,by rw [sameRead p eq,h.start],fun i hi => by rw [sameRead p eq,h.fixedRead i hi]⟩

theorem ownerAddr (c : Call) (k : Nat) :
    c.state + word ((conn c.q).toNat+k) = c.state+conn c.q+word k := by
  simp [word,BitVec.ofNat_add,BitVec.add_assoc]

theorem Ready.ownerRead (f : Ready c p s t) (e : Boundary c p s) (k : Nat) (hk : k+8 ≤ 1680) :
    loadWord p t (c.state+conn c.q+word k) = loadWord p s (c.state+conn c.q+word k) := by
  rw [←ownerAddr]
  exact f.fixedRead _ (by have := ownerRange e.valid; omega)

end Libp2p.StreamNew.RISCV64
