import Proofs.GSRpcRISCV64Delta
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
set_option maxHeartbeats 140000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open SeenFind (AtByte)

def pre (c : Call) (x : Word) := c.localMem.Contains x ∨ c.arg.Contains x
def edited (c : Call) (x : Word) := c.heap.Contains x ∨ AtByte c.input 8 x
theorem preOwned (x : Word) (h : pre c x) : c.owned x := .inr h
theorem editOwned (e : Boundary c p s) (x : Word) (h : edited c x) : c.owned x :=
  h.imp_right fun z => .inr (headPart e z)

theorem spillDelta (e : Boundary c p s) : Delta p c.localMem.Contains s (spills c p s) := by
  have first := Delta.word e (Delta.refl p c.localMem.Contains s) (.inl (.inl rfl))
    (fun j hj => region_contains_offset _ e.frameValid j (show j < 32 by omega)) c.caller
  have second := Delta.set e first (.inl (.inr (.inl rfl))) (fun _ h => framePart e (i:=8) (by decide) h) c.state
  exact Delta.set e second (.inl (.inr (.inr rfl))) (fun _ h => framePart e (i:=16) (by decide) h) c.input

theorem savedEq (c : Call) (p : Mapping) (s : Machine) :
    saved c p s = storeWord p (buffered c p s) (c.input+8) (word (total c.q)) := by
  simp only [saved,prepare,buffered]

theorem preparedDelta (e : Boundary c p s) : Delta p (pre c) s (saved c p s) := by
  have first := (spillDelta e).widen (Q:=pre c) (fun _ h => .inl h)
  have second := Delta.set e first (.inr (.inl (.inr (.inr rfl)))) (fun _ h => .inr (argPart e (i:=32) (by decide) h)) (body c.q)
  rw [savedEq,buffered]
  exact Delta.set e second (.inr (.inl (.inr (.inl rfl)))) (fun _ h => .inr (argPart e (i:=8) (by decide) h)) (word (total c.q))

theorem allocatedDelta (e : Boundary c p s) : Delta p (edited c) (saved c p s) (allocated c p s) := by
  apply afterAlloc e.valid (storeWord p) c.state c.input (saved c p s) (Delta p (edited c) (saved c p s))
  · exact Delta.set e (Delta.refl _ _ _) (.inr (.inl (.inl rfl))) (fun _ h => .inr h) _
  exact fun _ i hi _ d => Delta.set e d (.inr (.inr ⟨i,hi,rfl⟩)) (fun _ h => .inl (heapPart e hi h)) _

theorem ownedDelta (e : Boundary c p s) : Delta p c.owned s (allocated c p s) :=
  ((preparedDelta e).widen preOwned).chain (allocatedDelta e) (editOwned e)

theorem spillInput (e : Boundary c p s) (j : Nat) (hj : j+8 ≤ 40) :
    loadWord p (spills c p s) (c.input+word j) = loadWord p s (c.input+word j) :=
  Delta.read e (spillDelta e) (fun _ z => .inr (.inl z))
    (fun _ h => .inr (.inr (argPart e hj h))) (fun _ h z => e.distinct _ (.inr z) (argPart e hj h))

theorem heapInput (e : Boundary c p s) : GSAlloc.Inputs (loadWord p (saved c p s)) c.state (c.input+8) c.q.heap := by
  apply heapInputs e.valid e.inputs
  · rw [savedEq]
    exact latest e (buffered c p s) (.inr (.inl (.inr (.inl rfl)))) _
  intro i hi
  apply Delta.read e (preparedDelta e) preOwned (fun _ h => .inl (heapPart e hi h))
  intro x hx
  have g := heapPart e hi hx
  exact fun v => v.elim (e.disjoint _ g) (e.distinct _ (.inl g))

theorem receipt (e : Boundary c p s) : loadWord p (allocated c p s) c.input = chunk c.q := by
  apply afterAlloc e.valid (storeWord p) c.state c.input (saved c p s)
    (fun t => loadWord p t c.input = chunk c.q)
  · exact latest e _ (.inr (.inl (.inl rfl))) _
  intro t i hi x h
  exact (preserved e (m:=t) (.inr (.inr ⟨i,hi,rfl⟩)) (fun _ g => .inr (.inr (headPart e g)))
    (fun _ g z => e.distinct _ (.inl (heapPart e hi z)) (headPart e g)) x).trans h

theorem tailRead (e : Boundary c p s) (j : Nat) (lo : 16 ≤ j) (hj : j+8 ≤ 40) :
    loadWord p (allocated c p s) (c.input+word j) = loadWord p (buffered c p s) (c.input+word j) := by
  have here : ∀ x, AtByte (c.input+word j) 8 x → c.owned x := fun _ h => .inr (.inr (argPart e hj h))
  refine (Delta.read e (allocatedDelta e) (editOwned e) here ?_).trans ?_
  · rintro x h (st|arg)
    · exact e.distinct _ (.inl st) (argPart e hj h)
    apply separateWords (p:=c.input) (i:=j) (j:=0) hj (by decide) (by omega) h
    simpa [word,GSAlloc.word] using arg
  rw [savedEq]
  exact preserved e (m:=buffered c p s) (.inr (.inl (.inr (.inl rfl)))) here
    (fun _ h => separateWords (p:=c.input) (i:=j) (j:=8) hj (by decide) (by omega) h) _

theorem original (e : Boundary c p s) (j : Nat) (lo : 16 ≤ j) (hj : j+8 ≤ 32) :
    loadWord p (allocated c p s) (c.input+word j) = loadWord p s (c.input+word j) := by
  have f : j+8 ≤ 40 := by omega
  refine (tailRead e j lo f).trans (Eq.trans ?_ (spillInput e j f))
  exact preserved e (.inr (.inl (.inr (.inr rfl)))) (fun _ h => .inr (.inr (argPart e f h)))
    (fun _ h => separateWords (p:=c.input) (i:=j) (j:=32) f (by decide) (by omega) h) _

theorem bodyRead (e : Boundary c p s) : loadWord p (allocated c p s) (c.input+32) = body c.q :=
  (tailRead e 32 (by decide) (by decide)).trans (latest e _ (.inr (.inl (.inr (.inr rfl)))) _)

end Libp2p.GSRpc.RISCV64
