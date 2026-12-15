import Proofs.ConnOutRISCV64Setup
import Proofs.MsPutRISCV64Equal
import Proofs.NoiseOutRISCV64Equal

noncomputable section
namespace Libp2p.ConnOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte subrange)
open VarintLength.RISCV64 (patchByte patchWord_mem_congr)
open MsPut.RISCV64 (store writeByte byte_congr)

def Delta (p : Mapping) (P : Address → Prop) (s t : Machine) :=
  ∀ a : Address, (∀ x, P x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

variable {P Q : Address → Prop}
theorem Delta.refl (p : Mapping) (P : Address → Prop) (s : Machine) : Delta p P s s := fun _ _ => rfl

theorem Delta.chain (a : Delta p P s t) (b : Delta p Q t u)
    (inc : ∀ x, Q x → P x) : Delta p P s u :=
  fun k hk => (b k (fun x h => hk x (inc x h))).trans (a k hk)

theorem Delta.byte (d : Delta p P s t) {a : Address} (h : P a) (v : Byte) :
    Delta p P s (writeByte p t a v) := by
  intro x hx
  simp only [writeByte,patchByte,Std.ExtHashMap.getElem?_insert,beq_iff_eq,BitVec.toNat_inj,
    if_neg (Ne.symm (hx a h)),d _ hx]

theorem Delta.word (e : Boundary c p s) {m : Machine} (d : Delta p P m t)
    {a : Address} (ok : c.writable a) (inc : ∀ i < 8, P (address a i)) (v : Address) :
    Delta p P m (store p t a v) := by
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

theorem Delta.inside (e : Boundary c p s) {m : Machine} (d : Delta p P m t)
    (inc : ∀ x, P x → c.owned x) {a : Address} (ha : c.owned a) (out : ¬P a) :
    (p.view t).byteAt a = (p.view m).byteAt a :=
  d.view fun x hx eq => out ((e.injective _ _ ha (inc x hx) eq).symm ▸ hx)

theorem savedDelta (e : Boundary c p s) : Delta p c.wholeFrame.Contains s (saved c p s) := by
  have d := Delta.word e (Delta.refl p c.wholeFrame.Contains s) (a := c.frameBase)
    (.inl rfl) (fun j hj => frameAt e _ (by omega)) c.caller
  exact Delta.word e d (a := c.frameBase+16) (.inr (.inl rfl)) (frameWord e 16 (by decide)) c.conn

theorem stageDelta (e : Boundary c p s) : Delta p (AtByte c.buf 144) (saved c p s) (stage c p s) := by
  apply stageChanges (writeByte p) (store p) e.valid (Delta.refl _ _ _)
  · exact fun _ h _ x a => h.byte a x
  exact fun _ h x => Delta.word e h (.inr (.inr (.inl rfl))) (fun j hj => atAddr _ (by omega)) x

theorem stagedDelta (e : Boundary c p s) : Delta p c.wholeFrame.Contains s (stage c p s) :=
  (savedDelta e).chain (stageDelta e) (fun _ => stageInside e)

theorem keepImage (e : Boundary c p s) (d : Delta p P s t) (inc : ∀ a, P a → c.owned a) :
    ImageMapped (p.view t) c.base := by
  intro j hj
  have len : image.length ≤ executableExtent := by decide +kernel
  exact (Delta.outside e d inc (.inl (region_contains_offset _ e.textValid j
    (Nat.lt_of_lt_of_le hj len)))).trans (e.image _ hj)

theorem stableMs (h : Stable p s t) (v : MsPut.RISCV64.Stable p t u) : Stable p s u := by
  apply h.trans
  refine ⟨fun r hr => v.registers r ?_,v.tags,v.effects,v.cycles,v.choices,v.memory⟩
  cases r <;> first | rfl | contradiction

theorem stableNoise (h : Stable p s t) (v : NoiseOut.RISCV64.Stable p t u) : Stable p s u := by
  apply h.trans
  refine ⟨fun r hr => v.1.registers r ?_,v.1.tags,v.1.effects,v.1.cycles,v.1.choices,v.2⟩
  cases r <;> first | rfl | contradiction

theorem stageMem (v : Valid c.q) (same : t.mem = (saved c p s).mem) :
    (MsPut.RISCV64.expected p t c.buf c.q.message).mem = (stage c p s).mem := by
  have fill (i n : Nat) (x y : Machine) (m : x.mem = y.mem) :
      (MsPut.fill c.q.message (writeByte p) (MsPut.dest c.buf c.q.message) i x n).mem =
      (MsPut.fill c.q.message (writeByte p) (MsPut.dest c.buf c.q.message) i y n).mem := by
    induction n generalizing i x y with
    | zero => exact m
    | succ n ih => exact ih (i+1) _ _ (byte_congr m)
  unfold stage MsPut.RISCV64.expected
  rw [← MsPut.layout_eq _ _ _ v.1,← MsPut.layout_eq _ _ _ v.1]
  unfold MsPut.layout
  apply fill
  apply patchWord_mem_congr
  split
  · exact byte_congr same
  · exact byte_congr (byte_congr same)

end Libp2p.ConnOut.RISCV64
