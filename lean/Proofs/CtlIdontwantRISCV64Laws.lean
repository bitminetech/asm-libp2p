import Proofs.CtlIdontwantStorage
import Proofs.QFinRISCV64Ops
import Proofs.CtlIdontwantRISCV64Invariant
import Proofs.SeenFindTransport
import Proofs.StreamFreeRISCV64Equal
noncomputable section
namespace Libp2p.CtlIdontwant.RISCV64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte subrange)
def storage (c : Call) (p : Mapping) (s : Machine) : Storage Machine :=
  ⟨c.actions,c.ring,loadWord p,storeWord p,storeByte p,Delta p c.owned s⟩

theorem actionPart (e : Boundary c p s) {a : Address} (h : AtByte c.actions 64 a) :
    c.actionMem.Contains a := by
  obtain ⟨j,rfl⟩ := h
  exact region_contains_offset _ e.actionValid _ j.isLt

theorem ringPart (e : Boundary c p s) {a : Address} (h : AtByte c.ring (48*c.q.slots.toNat) a) :
    c.ringMem.Contains a := by
  obtain ⟨j,rfl⟩ := h
  exact region_contains_offset _ e.ringValid _ j.isLt

theorem byteDelta (p : Mapping) {P : Word → Prop} (d : Delta p P s t)
    {a : Word} (ok : P a) (x : Byte) : Delta p P s (storeByte p t a x) := by
  intro z away
  have nz : (p.physical a).toNat ≠ z.toNat := fun eq =>
    away a ok (BitVec.eq_of_toNat_eq eq.symm)
  simpa [storeByte,VarintLength.RISCV64.patchByte,Std.ExtHashMap.getElem?_insert,nz] using d z away

theorem laws (e : Boundary c p s) : Laws (storage c p s) c.q := by
  have d : Apart (storage c p s) c.q := fun _ h j => e.distinct _ (actionPart e h) (ringPart e j)
  have inc (i : Nat) (hi : i < 8) (x) (h : AtByte (c.actions+word (8 * i)) 8 x) :
      c.owned x := .inl (actionPart e (subrange (8 * i) (n:=8) (by omega) h))
  refine ⟨?_,?_,?_,?_,?_,d.slots⟩
  · intro m a safe ok v
    exact Delta.word e safe ok (wordOwned e ok) v
  · intro m a safe ok v
    exact byteDelta p safe (.inr (ringPart e ok.inside)) v
  · intro m a ok v
    exact latest e m ok v
  · intro m a ok v i hi ne
    exact preserved e ok (inc i hi) (fun _ h => ok.outside d hi ne h) v
  · intro m a ok v i hi
    have delta := byteDelta p (Delta.refl p (fun x => x = a) m) (a:=a) rfl v
    apply Delta.read e delta _ (inc i hi)
    · rintro _ hx rfl
      exact d _ (subrange (8 * i) (n:=8) (by omega) hx) ok.inside
    rintro _ rfl
    exact .inr (ringPart e ok.inside)

theorem initialReady (e : Boundary c p s) : Ready (storage c p s) c.q s c.q.budget c.q.head :=
  ⟨Delta.refl _ _ _,by simpa [storage,word] using e.inputs.1,
    e.inputs.2.1,e.slotsIn,e.budgetIn,e.heartbeatIn,e.headIn⟩

theorem currentData {left head : Word} (e : Boundary c p s) (z : Ready (storage c p s) c.q t left head)
    (j : Nat) (hj : j < c.q.input.length) :
    (p.view t).byteAt (source c.q c.request+word j) = byteAt c.q j := by
  have ok : c.requestMem.Contains (source c.q c.request+word j) := by
    unfold source word
    rw [address_offset]
    exact region_contains_offset _ e.requestValid _ (show c.q.offset+j < c.q.offset+c.q.input.length by omega)
  exact (Delta.outside e z.safe (fun _ h => h) (.inr (.inl ok))).trans (e.inputs.2.2 _ hj)

end Libp2p.CtlIdontwant.RISCV64
