import Proofs.ScoreMeshLeaveRISCV64Equal
import Proofs.MeshRemoveRISCV64Entry
noncomputable section
namespace Libp2p.MeshRemove.RISCV64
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



theorem stackWrites (e : Boundary c p s) :
    Delta p c.localMem.Contains s (locals c p s) := by
  have d : Delta p c.localMem.Contains s s := Delta.refl _ _ _
  have h := Delta.word e d (.inl (.inr (.inr rfl))) (localByte e (.inr (.inr rfl))) c.caller
  have g := Delta.word e h (.inl (.inl rfl)) (localByte e (.inl rfl)) c.cell
  exact Delta.word e g (.inl (.inr (.inl rfl))) (localByte e (.inr (.inl rfl))) c.topic

theorem storedField (e : Boundary c p s) {a : Address} (ha : c.field a) :
    loadWord p (locals c p s) a = loadWord p s a := by
  have ok : c.readable a 8 := ⟨rfl,.inl ha⟩
  have ne {b} (h : c.localWord b) : b ≠ a := by
    rintro rfl; exact e.frameAway _ h ha
  unfold locals saved
  rw [away e (.inl (.inr (.inl rfl))) ok (ne (.inr (.inl rfl))),
    away e (.inl (.inl rfl)) ok (ne (.inl rfl)),
    away e (.inl (.inr (.inr rfl))) ok (ne (.inr (.inr rfl)))]

theorem enterChildBoundary (e : Boundary c p s) (h : Entered c p s t) :
    ScoreMeshLeave.RISCV64.Boundary c.child p t := by
  have d := (stackWrites e).same h.mem
  apply e.environment _ h.stable _ _ h.pc h.ra h.sp h.cell h.topic h.now h.scoring _
    e.buffers.toBuffers _ e.finishPC
  · intro i hi
    have len : ScoreMeshLeave.RISCV64.image.length ≤ ScoreMeshLeave.RISCV64.executableExtent := by decide +kernel
    exact (d.outside e (fun _ => Or.inl) (.inr (.inr (.inr (.inl ⟨i,
      Nat.lt_of_lt_of_le hi len,rfl⟩))))).trans (e.body _ hi)
  · intro i hi
    have len : Decay.RISCV64.image.length ≤ Decay.RISCV64.executableExtent := by decide +kernel
    exact (d.outside e (fun _ => Or.inl) (.inr (.inr (.inr (.inr ⟨i,
      Nat.lt_of_lt_of_le hi len,rfl⟩))))).trans (e.squareImage _ hi)
  · have := e.stackAligned; unfold Call.frame; bv_omega
  · rw [sameRead p h.mem]
    constructor
    · exact (storedField e (.inr (.inl rfl))).trans e.inputs.fields.scoringValue
    · exact (storedField e (.inr (.inr (.inl rfl)))).trans e.inputs.fields.used
    · exact (storedField e (.inr (.inr (.inr (.inl rfl))))).trans e.inputs.fields.flags
    · exact (storedField e (.inr (.inr (.inr (.inr (.inl rfl)))))).trans e.inputs.fields.member
    · exact (storedField e (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))).trans e.inputs.fields.now
    · exact (storedField e (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))).trans e.inputs.fields.graft
    · exact (storedField e (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))).trans e.inputs.fields.activation
    · exact (storedField e (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))).trans e.inputs.fields.deliveries
    · exact (storedField e (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))).trans e.inputs.fields.threshold
    · exact (storedField e (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl)))))))))))).trans e.inputs.fields.failure

theorem keepAcross {a b f : Option (BitVec 32)} {x y : Option (BitVec 64)}
    (first : BehaviourPenalty.RISCV64.Control a x b y)
    {z : Option (BitVec 64)} (next : BehaviourPenalty.RISCV64.Control b y f z) :
    BehaviourPenalty.RISCV64.Control a x f z := by
  induction next with
  | same => exact first
  | flags prior bits ih => exact .flags ih bits


theorem returned (a : Stable p s t) (d : ScoreMeshLeave.RISCV64.Stable p t u) :
    Stable p s u :=
  ⟨fun r h f m => (d.registers r h f m).trans (a.registers r h f m),
   d.tags.trans a.tags,d.effects.trans a.effects,d.cycles.trans a.cycles,d.choices.trans a.choices,
   a.ordinary.trans d.ordinary,keepAcross a.control d.control,fun i => d.initialized (a.initialized i)⟩

end Libp2p.MeshRemove.RISCV64
