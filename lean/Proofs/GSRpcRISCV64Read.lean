import Proofs.GSRpcRISCV64Spills
noncomputable section
namespace Libp2p.GSRpc.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 240000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open SeenFind (AtByte)
open MsPut.RISCV64 (writeByte byte_congr)

theorem localRead (e : Boundary c p s) {a : Address} (loc : ∀ x, AtByte a 8 x → c.localMem.Contains x) :
    loadWord p (allocated c p s) a = loadWord p (spills c p s) a := by
  have here : ∀ x, AtByte a 8 x → c.owned x := fun _ h => .inr (.inl (loc _ h))
  have away := fun x h => e.distinct x (.inr (loc x h))
  refine (Delta.read e (allocatedDelta e) (editOwned e) here ?_).trans ?_
  · rintro x hx (hp|hp)
    · exact e.disjoint _ hp (loc _ hx)
    exact away _ hx (headPart e hp)
  rw [savedEq,buffered]
  refine (preserved e (m:=storeWord p (spills c p s) (c.input+32) (body c.q)) (.inr (.inl (.inr (.inl rfl)))) here
    (fun _ h z => away _ h (argPart e (i:=8) (by decide) z)) (word (total c.q))).trans ?_
  exact preserved e (.inr (.inl (.inr (.inr rfl)))) here (fun _ h z => away _ h (argPart e (i:=32) (by decide) z)) _

theorem pointers (e : Boundary c p s) :
    loadWord p (allocated c p s) (c.frame+8) = c.state ∧
    loadWord p (allocated c p s) (c.frame+16) = c.input := by
  have f := fun x h => framePart e (i:=8) (x:=x) (by decide) h
  rw [localRead e (a:=c.frame+8) f,localRead e (a:=c.frame+16) (fun _ h => framePart e (i:=16) (by decide) h),spills]
  refine ⟨?_,latest e _ (.inl (.inr (.inr rfl))) _⟩
  refine Eq.trans (preserved e (.inl (.inr (.inr rfl))) (fun _ h => .inr (.inl (f _ h))) ?_ _) (latest e _ (.inl (.inr (.inl rfl))) _)
  exact fun _ h => separateWords (p:=c.frame) (i:=8) (j:=16) (by decide) (by decide) (by decide) h

theorem spilledLink (e : Boundary c p s) : loadWord p (spills c p s) c.frame = c.caller := by
  have f : ∀ x, AtByte c.frame 8 x → c.owned x :=
    fun _ h => .inr (.inl (framePart e (i:=0) (by decide) (by simpa [word,GSAlloc.word] using h)))
  have apart (i : Nat) (lo : 8 ≤ i) (hi : i+8 ≤ 40) : ∀ x, AtByte c.frame 8 x → ¬AtByte (c.frame+word i) 8 x :=
    fun _ h => separateWords (p:=c.frame) (i:=0) (j:=i) (by decide) hi (by omega)
      (by simpa [word,GSAlloc.word] using h)
  unfold spills
  rw [preserved e (.inl (.inr (.inr rfl))) f (apart 16 (by decide) (by decide)),
    preserved e (.inl (.inr (.inl rfl))) f (apart 8 (by decide) (by decide))]
  exact latest e _ (.inl (.inl rfl)) _

theorem emitDelta {P : Word → Prop} (d : Delta p P s t) (a : Word) (xs : List Byte)
    (fits : ∀ i < xs.length, P (a+word i)) : Delta p P s (emit (writeByte p) a t xs) := by
  induction xs generalizing t a with
  | nil => exact d
  | cons x xs ih =>
    apply ih (d.byte (by simpa [word,GSAlloc.word] using fits 0 (by simp)) x)
    intro i hi
    simpa [word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc] using fits (1 + i) (by simp; omega)

theorem encodedDelta (e : Boundary c p s) : Delta p c.heap.Contains (allocated c p s) (encoded c p s) := by
  unfold encoded encode
  split
  · exact Delta.refl _ _ _
  · rename_i nz
    exact emitDelta (Delta.refl _ _ _) _ _ (fun i hi => payloadPart e nz ⟨i,hi,rfl⟩)

theorem resultEq (c : Call) (p : Mapping) (s : Machine) :
    result c p s = storeWord p (encoded c p s) (c.input+8) (place c.q) := by
  simp only [result,reference,id,encoded,allocated,saved]

theorem finalDelta (e : Boundary c p s) : Delta p c.owned s (result c p s) := by
  rw [resultEq]
  exact Delta.word e ((ownedDelta e).chain (encodedDelta e) (fun _ h => .inl h)) (.inr (.inl (.inr (.inl rfl)))) (wordOwned e (.inr (.inl (.inr (.inl rfl))))) _

theorem link (e : Boundary c p s) : loadWord p (result c p s) c.frame = c.caller := by
  have f : ∀ x, AtByte c.frame 8 x → c.localMem.Contains x :=
    fun _ h => framePart e (i:=0) (by decide) (by simpa [word,GSAlloc.word] using h)
  have g : ∀ x, AtByte c.frame 8 x → c.owned x := fun _ h => .inr (.inl (f _ h))
  rw [resultEq,preserved e (.inr (.inl (.inr (.inl rfl)))) g (fun _ h z =>
    e.distinct _ (.inr (f _ h)) (argPart e (i:=8) (by decide) z))]
  rw [Delta.read e (encodedDelta e) (fun _ h => .inl h) g (fun _ h z => e.disjoint _ z (f _ h)),
    localRead e f,spilledLink e]

theorem pieces (e : Boundary c p s) (h : Delta p c.heap.Contains (allocated c p s) t) :
    loadWord p t (c.input+24) = c.q.field ∧ loadWord p t (c.input+16) = c.q.length := by
  have field (j : Nat) (lo : 16 ≤ j) (hi : j+8 ≤ 32) :
      loadWord p t (c.input+word j) = loadWord p s (c.input+word j) := by
    have here := fun x z => argPart e (x:=x) (i:=j) (by omega) z
    exact (Delta.read e h (fun _ v => .inl v) (fun _ z => .inr (.inr (here _ z)))
      (fun _ z v => e.distinct _ (.inl v) (here _ z))).trans (original e j lo hi)
  exact ⟨(field 24 (by decide) (by decide)).trans e.inputs.field,
    (field 16 (by decide) (by decide)).trans e.inputs.length⟩

end Libp2p.GSRpc.RISCV64
