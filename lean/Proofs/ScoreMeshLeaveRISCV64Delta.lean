import Proofs.HeapFreeRISCV64Equal
import Proofs.ScoreMeshLeaveRISCV64Frame
noncomputable section
namespace Libp2p.ScoreMeshLeave.RISCV64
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


theorem sameRead (p : Mapping) (eq : t.mem = u.mem) : loadWord p t = loadWord p u :=
  HeapFree.RISCV64.sameRead p eq

open VarintLength.RISCV64 (patchByte patchWord_mem_congr)
abbrev Byte := BitVec 8

def Delta (p : Mapping) (P : Address → Prop) (s t : Machine) :=
  ∀ a : Address, (∀ x, P x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

variable {P Q : Address → Prop}
theorem Delta.refl (p : Mapping) (P : Address → Prop) (s : Machine) : Delta p P s s := fun _ _ => rfl

theorem Delta.chain (a : Delta p P s t) (b : Delta p Q t u)
    (inc : ∀ x, Q x → P x) : Delta p P s u :=
  fun k hk => (b k (fun x h => hk x (inc x h))).trans (a k hk)

theorem Delta.word (e : Boundary c p s) {m : Machine} (d : Delta p P m t)
    {a : Address} (ok : c.writable a) (inc : ∀ i < 8, P (address a i)) (v : Address) :
    Delta p P m (storeWord p t a v) := by
  intro x hx
  refine (ShellPollSet.RISCV64.patchWord_outside t (p.physical a) v x ?_).trans (d _ hx)
  exact fun j hj eq => hx _ (inc j hj) (eq.trans (e.contiguous _ ok j hj).symm)

theorem Delta.view (d : Delta p P s t) {a : Address} (away : ∀ x, P x → p.physical a ≠ p.physical x) :
    (p.view t).byteAt a = (p.view s).byteAt a := congrArg (fun x : Option Byte => x.getD 0) (d _ away)

theorem Delta.same (d : Delta p P s t) (eq : u.mem = t.mem) : Delta p P s u := by
  intro x hx; rw [eq];exact d _ hx

theorem Delta.outside (e : Boundary c p s) {m : Machine} (d : Delta p P m t)
    (inc : ∀ x, P x → c.owned x) {a : Address} (ha : c.protected a) :
    (p.view t).byteAt a = (p.view m).byteAt a := d.view fun x hx => e.apart x (inc x hx) _ ha

theorem keepImage (e : Boundary c p s) (d : Delta p P s t) (inc : ∀ a, P a → c.owned a) :
    ImageMapped (p.view t) c.base := by
  intro j hj
  have len : image.length ≤ executableExtent := by decide +kernel
  exact (Delta.outside e d inc (.inl (region_contains_offset _ e.textValid j
    (Nat.lt_of_lt_of_le hj len)))).trans (e.image _ hj)

theorem storeEq {m : Machine} (h : t.mem = m.mem) (a v : Word) (p : Mapping) :
    (storeWord p t a v).mem = (storeWord p m a v).mem :=
  VarintLength.RISCV64.patchWord_mem_congr _ _ _ _ h



theorem Delta.widen (h : Delta p P s t) (inc : ∀ x, P x → Q x) : Delta p Q s t :=
  fun a ha => h a (fun x hx => ha _ (inc x hx))


open SeenFind (AtByte)

theorem Delta.read (e : Boundary c p s) {m : Machine} (d : Delta p P m t)
    (inc : ∀ x, P x → c.owned x) {a : Word} (here : ∀ x, AtByte a 8 x → c.owned x)
    (away : ∀ x, AtByte a 8 x → ¬P x) : loadWord p t a = loadWord p m a := by
  apply mapped_equal
  intro i hi
  apply d.view
  intro x hx eq
  have ha : AtByte a 8 (a+BitVec.ofNat 64 i) := ⟨⟨i,hi⟩,rfl⟩
  exact away _ ha ((e.injective _ _ (here _ ha) (inc _ hx) eq).symm ▸ hx)

theorem Delta.set (e : Boundary c p s) {m : Machine} (d : Delta p P m t)
    {a : Word} (ok : c.writable a) (here : ∀ x, AtByte a 8 x → P x) (v : Word) :
    Delta p P m (storeWord p t a v) :=
  Delta.word e d ok (fun _ hi => here _ ⟨⟨_,hi⟩,rfl⟩) v

theorem latest (e : Boundary c p s) (m : Machine) {a : Word} (ok : c.writable a) (v : Word) :
    loadWord p (storeWord p m a v) a = v := mapped_saved_word p m a v (e.contiguous _ ok)


theorem away (e : Boundary c p s) {m : Machine} {a b : Word}
    (w : c.writable b) (r : c.readable a 8) (ne : b ≠ a) (v : Word) :
    loadWord p (storeWord p m b v) a = loadWord p m a := by
  apply mapped_equal
  intro i hi
  apply congrArg (fun x : Option Byte => x.getD 0)
  exact ShellPollSet.RISCV64.patchWord_outside _ _ _ _ fun j hj => e.isolated b w a r ne j hj i hi

theorem localByte (e : Boundary c p s) {a : Word} (h : c.localWord a) :
    ∀ j < 8, c.localMem.Contains (address a j) := by
  intro j hj
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact region_contains_offset _ e.frameValid j (show j < 48 by omega)
  · exact framePart e (i:=8) (by decide) ⟨⟨j,hj⟩,rfl⟩
  · exact framePart e (i:=16) (by decide) ⟨⟨j,hj⟩,rfl⟩
  · exact framePart e (i:=24) (by decide) ⟨⟨j,hj⟩,rfl⟩
  · exact framePart e (i:=40) (by decide) ⟨⟨j,hj⟩,rfl⟩

theorem apart (e : Boundary c p s) {a b : Word} (ha : c.counter a) (hb : c.localWord b) :
    a ≠ b := by
  rintro rfl
  exact e.frameAway _ hb (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ha)))))))))

abbrev Frame (c : Call) (p : Mapping) (m t : Machine) := Delta p c.localMem.Contains m t

theorem Frame.word {m : Machine} (e : Boundary c p s) (h : Frame c p m t) {a : Word}
    (ha : c.localWord a) (v : Word) : Frame c p m (storeWord p t a v) :=
  Delta.word e h (.inl ha) (localByte e ha) _

theorem Frame.read {m : Machine} (e : Boundary c p s) (h : Frame c p m t) {a : Word}
    (ha : c.counter a) : loadWord p t a = loadWord p m a := by
  apply Delta.read e h (fun _ hl => .inl hl)
  · rintro _ ⟨⟨j,hj⟩,rfl⟩
    exact wordOwned e (.inr ha) j hj
  rintro _ ⟨⟨j,hj⟩,rfl⟩ hl
  apply (e.separate _ hl).1
  change a = c.cell + 40 at ha
  subst a
  change c.conn.Contains (address (address c.cell 40) j)
  unfold address ScoreMeshLeave.word
  rw [address_offset]
  exact region_contains_offset _ e.connValid (40+j) (show 40+j < 64 by omega)

theorem Frame.set {m : Machine} (h : Frame c p m t) (a v : Word) :
    Frame c p (storeWord p m a v) (storeWord p t a v) := by
  intro x hx
  by_cases hit : ∃ i < 8, x = address (p.physical a) i
  · obtain ⟨i,hi,rfl⟩ := hit
    exact (VarintLength.RISCV64.patchWord_byte t _ v i hi).trans
      (VarintLength.RISCV64.patchWord_byte m _ v i hi).symm
  have miss : ∀ i < 8, x ≠ address (p.physical a) i := fun i hi eq => hit ⟨i,hi,eq⟩
  exact (ShellPollSet.RISCV64.patchWord_outside _ _ _ _ miss).trans
    ((h _ hx).trans (ShellPollSet.RISCV64.patchWord_outside _ _ _ _ miss).symm)

theorem Frame.overwrite {m : Machine} {a v : Word}
    (h : Frame c p (storeWord p m a v) t) (w : Word) :
    Frame c p (storeWord p m a w) (storeWord p t a w) := by
  intro x hx
  by_cases hit : ∃ i < 8, x = address (p.physical a) i
  · obtain ⟨i,hi,rfl⟩ := hit
    exact (VarintLength.RISCV64.patchWord_byte t _ w i hi).trans
      (VarintLength.RISCV64.patchWord_byte m _ w i hi).symm
  have miss : ∀ i < 8, x ≠ address (p.physical a) i := fun i hi eq => hit ⟨i,hi,eq⟩
  exact (ShellPollSet.RISCV64.patchWord_outside _ _ _ _ miss).trans
    ((h _ hx).trans ((ShellPollSet.RISCV64.patchWord_outside _ _ _ _ miss).trans
      (ShellPollSet.RISCV64.patchWord_outside _ _ _ _ miss).symm))

end Libp2p.ScoreMeshLeave.RISCV64
