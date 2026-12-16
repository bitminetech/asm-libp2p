import Proofs.ScoreValidRISCV64Called
import Proofs.ScoreDeliveryRISCV64Equal
noncomputable section
namespace Libp2p.ScoreValid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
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



open BehaviourPenalty.RISCV64 (Control)
private theorem composeControl {a b d f g h} (l : Control a b d f) (r : Control d f g h) :
    Control a b g h := by
  induction r with
  | same => exact l
  | flags _ bits ih => exact .flags ih bits

variable {x : Delivery} {xs : List Delivery} {m : Machine} {a : Word}

theorem preservedState (st : Stable p s t) {d : ScoreDelivery.RISCV64.Call}
    (abi : ScoreDelivery.RISCV64.ABI d p t u) (val : ScoreDelivery.RISCV64.Value d p t u) :
    Stable p s u ∧ controls u = raised (controls t) d.q := by
  have keep := abi.1
  exact ⟨⟨fun r ok fc ms => (keep.registers r ok fc ms).trans (st.registers r ok fc ms),
    keep.tags.trans st.tags,keep.effects.trans st.effects,keep.cycles.trans st.cycles,
    keep.choices.trans st.choices,st.ordinary.trans keep.ordinary,
    composeControl st.control keep.control,fun h => keep.initialized (st.initialized h)⟩,val.2.2⟩

theorem sameWrite (x : Delivery) (h : SameOutside c p m t) (a v : Word) :
    SameOutside c p (storeWord p m a v) (storeWord p t a v) :=
  ScoreDelivery.RISCV64.Frame.set (c:=c.inner x) h a v

private theorem congrScore (x : Delivery) (base : Word) (d : ScoreDelivery.Request)
    (h : SameOutside c p m u) :
    SameOutside c p (ScoreDelivery.reference .riscv64 (storeWord p) base d m)
      (ScoreDelivery.reference .riscv64 (storeWord p) base d u) := by
  unfold ScoreDelivery.reference
  split
  · have f : SameOutside c p (ScoreDelivery.firstStep .riscv64 (storeWord p) base d m)
        (ScoreDelivery.firstStep .riscv64 (storeWord p) base d u) := by
      unfold ScoreDelivery.firstStep
      split
      · exact h
      exact sameWrite x h _ _
    unfold ScoreDelivery.meshStep
    split
    · exact sameWrite x f _ _
    exact f
  exact h

set_option maxHeartbeats 300000
theorem sameMem {n : Machine} (h : SameOutside c p m n) (eq : u.mem = n.mem) :
    SameOutside c p m u := by
  intro i miss
  rw [eq]; exact h i miss

theorem combine {n : Machine} (h : SameOutside c p m n) (g : SameOutside c p n u) :
    SameOutside c p m u := fun i hi => (g i hi).trans (h i hi)

private theorem prepareCongr (a : Word) (x : Delivery) (xs : List Delivery) (h : SameOutside c p m t) :
    SameOutside c p (prepare (storeWord p) c.input a x xs m) (prepare (storeWord p) c.input a x xs t) := by
  unfold prepare
  exact sameWrite x (sameWrite x (sameWrite x h _ _) _ _) _ _

private theorem adapt (c : Call) (p : Mapping) (x : Delivery)
    (h : ScoreDelivery.RISCV64.Value (c.inner x) p t u) :
    SameOutside c p (ScoreDelivery.reference .riscv64 (storeWord p) c.state (charge c.q.cfg x) t) u := by
  have v := h.1
  unfold ScoreDelivery.RISCV64.result Call.inner at v
  have eq : ScoreDelivery.RISCV64.storeWord p = storeWord p := rfl
  rw [eq] at v
  exact v

theorem afterMem {n : Machine} (prior : SameOutside c p n m) (args : Arguments c p s t u m a x xs)
    {y : Machine} (val : ScoreDelivery.RISCV64.Value (c.inner x) p u y) :
    SameOutside c p (after c p a x xs n) y := by
  have input := sameMem (prepareCongr a x xs prior) (u:=u) args.mem
  unfold after applyOne
  rw [id_eq]
  exact combine (congrScore x c.state (charge c.q.cfg x) input) (adapt c p x val)

set_option maxHeartbeats 6000000
open SeenFind (AtByte)
theorem resumeData (e : Boundary c p s) (args : Arguments c p s t u m a x xs)
    {y : Machine} (d : Delta p c.updates u y) :
    loadWord p y (c.frame+24) = a+2 ∧ loadWord p y (c.frame+32) = word xs.length := by
  have w : c.writable (c.frame+24) := .inr (.inr (.inl rfl))
  have z : c.writable (c.frame+32) := .inr (.inr (.inr (.inl rfl)))
  have r : c.writable (c.frame+40) := .inr (.inr (.inr (.inr (.inl rfl))))
  have one : ∀ v, AtByte (c.frame+24) 8 v → c.localMem.Contains v :=
    fun _ h => framePart e (i:=24) (by decide) h
  have two : ∀ v, AtByte (c.frame+32) 8 v → c.localMem.Contains v :=
    fun _ h => framePart e (i:=32) (by decide) h
  have inc : ∀ v, c.updates v → c.owned v := fun _ h => .inr (.inr h)
  have p1 : ∀ v, AtByte (c.frame+24) 8 v → c.owned v := fun v h => Or.inl (one v h)
  have p2 : ∀ v, AtByte (c.frame+32) 8 v → c.owned v := fun v h => Or.inl (two v h)
  rw [Delta.read e d inc p1 (fun v h => e.separate _ (one v h)),
      Delta.read e d inc p2 (fun v h => e.separate _ (two v h)),sameRead p args.mem,prepShape]
  constructor
  · refine (preserved e r p1 ?_ _).trans ((preserved e z p1 ?_ _).trans (latest e _ w _))
    · exact fun _ h => apart (i:=24) (j:=40) (by decide) (by decide) (by decide) h
    exact fun _ h => apart (i:=24) (j:=32) (by decide) (by decide) (by decide) h
  refine (preserved e r p2 ?_ _).trans (latest e _ z _)
  exact fun _ h => apart (i:=32) (j:=40) (by decide) (by decide) (by decide) h

end Libp2p.ScoreValid.RISCV64
