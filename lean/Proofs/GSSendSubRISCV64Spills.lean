import Proofs.GSSendSubRISCV64Delta
noncomputable section
namespace Libp2p.GSSendSub.RISCV64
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


theorem topicSlotWord (e : Boundary c p s) :
    GSAlloc.Slot c.q.heap (c.q.topic.toNat+16) := by
  have := e.valid.topic
  unfold GSAlloc.Slot GSAlloc.Request.extent
  omega

theorem topicLoc (c : Call) :
    topicSlot c.state c.q+16 = c.state + word (c.q.topic.toNat+16) := by
  simp [topicSlot,word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc]

theorem initialLength (e : Boundary c p s) :
    loadWord p (spills c p s) (topicSlot c.state c.q+16) = count c.q := by
  refine Eq.trans ?_ e.inputs.count
  rw [topicLoc]
  exact Delta.read e (spillDelta e) (fun _ h => .inr (.inl h))
    (fun _ h => .inl (heapPart e (topicSlotWord e) h))
    (fun _ h => e.disjoint _ (heapPart e (topicSlotWord e) h))

theorem initialTopic (e : Boundary c p s) :
    loadWord p (spills c p s) (c.input+48) = c.q.topic :=
  (Delta.read e (spillDelta e) (fun _ h => .inr (.inl h))
    (fun _ h => .inr (.inr (argPart e (i:=48) (by decide) h)))
    (fun x h z => e.distinct x (.inr z) (argPart e (i:=48) (by decide) h))).trans e.inputs.topic

theorem initialSubscribe (e : Boundary c p s) :
    loadWord p (spills c p s) (c.input+56) = inner c.q :=
  (Delta.read e (spillDelta e) (fun _ h => .inr (.inl h))
    (fun _ h => .inr (.inr (argPart e (i:=56) (by decide) h)))
    (fun x h z => e.distinct x (.inr z) (argPart e (i:=56) (by decide) h))).trans e.inputs.subscribe

theorem initialWantsbit (e : Boundary c p s) :
    loadWord p (spills c p s) (c.input+64) = flag (wants c.q) :=
  (Delta.read e (spillDelta e) (fun _ h => .inr (.inl h))
    (fun _ h => .inr (.inr (argPart e (i:=64) (by decide) h)))
    (fun x h z => e.distinct x (.inr z) (argPart e (i:=64) (by decide) h))).trans e.inputs.wantsBit

theorem initialSendsbit (e : Boundary c p s) :
    loadWord p (spills c p s) (c.input+72) = flag (sends c.q) :=
  (Delta.read e (spillDelta e) (fun _ h => .inr (.inl h))
    (fun _ h => .inr (.inr (argPart e (i:=72) (by decide) h)))
    (fun x h z => e.distinct x (.inr z) (argPart e (i:=72) (by decide) h))).trans e.inputs.sendsBit

theorem savedEq (c : Call) (p : Mapping) (s : Machine) :
    saved c p s = storeWord p (sized c p s) (c.input+24) 1 := by
  simp only [saved,prepare,sized,buffered,rpc]

theorem w16 (c : Call) : c.writable (c.input+16) := .inr (.inl (.inr (.inr (.inl rfl))))
theorem w24 (c : Call) : c.writable (c.input+24) := .inr (.inl (.inr (.inr (.inr (.inl rfl)))))
theorem w56 (c : Call) : c.writable (c.input+56) := .inr (.inl (.inr (.inr (.inr (.inr rfl)))))

def prepArea (c : Call) (a : Word) := AtByte (c.input+16) 8 a ∨ AtByte (c.input+24) 8 a ∨ AtByte (c.input+56) 8 a

theorem prepOwned (e : Boundary c p s) (x : Word) (h : prepArea c x) : c.arg.Contains x :=
  h.elim (argPart e (i:=16) (by decide)) (fun h => h.elim (argPart e (i:=24) (by decide)) (argPart e (i:=56) (by decide)))

theorem editsDelta (e : Boundary c p s) : Delta p (prepArea c) (spills c p s) (saved c p s) := by
  rw [savedEq,sized,buffered]
  exact Delta.set e (Delta.set e (Delta.refl _ _ _) (w16 c) (fun _ h => .inl h) (rpc c.q).length)
    (w24 c) (fun _ h => .inr (.inl h)) 1

theorem preparedDelta (e : Boundary c p s) : Delta p (pre c) s (saved c p s) :=
  ((spillDelta e).widen (fun _ h => Or.inl h)).chain (editsDelta e) (fun _ h => .inr (prepOwned e _ h))

theorem reserveInputs (e : Boundary c p s) : GSRpc.Inputs (loadWord p (saved c p s)) c.state c.input (rpc c.q) := by
  apply rpcInputs e.valid e.inputs
  · rw [savedEq]
    refine (preserved e (w24 c) (fun _ h => .inr (.inr (argPart e (i:=16) (by decide) h))) ?_ 1).trans
      (latest e (buffered c p s) (w16 c) (rpc c.q).length)
    exact fun _ h => apart (p:=c.input) (i:=16) (j:=24) (by decide) (by decide) (by decide) h
  · rw [savedEq]
    exact latest e (sized c p s) (w24 c) 1
  intro i hi
  apply Delta.read e (preparedDelta e) preOwned (fun _ h => .inl (heapPart e hi h))
  intro x hx
  have g := heapPart e hi hx
  exact fun v => v.elim (e.disjoint _ g) (e.distinct _ (.inl g))


theorem peer (e : Boundary c p s) : loadWord p (saved c p s) (c.input+40) = word c.q.push.peer := by
  have arg (x : Word) (h : AtByte (c.input+40) 8 x) := argPart e (i:=40) (by decide) h
  refine (Delta.read e (editsDelta e) (fun x h => .inr (.inr (prepOwned e x h)))
    (fun x h => .inr (.inr (arg x h))) ?_).trans ?_
  · rintro x hx (z|z|z)
    · exact apart (p:=c.input) (i:=40) (j:=16) (by decide) (by decide) (by decide) hx z
    · exact apart (p:=c.input) (i:=40) (j:=24) (by decide) (by decide) (by decide) hx z
    exact apart (p:=c.input) (i:=40) (j:=56) (by decide) (by decide) (by decide) hx z
  exact (Delta.read e (spillDelta e) (fun _ h => .inr (.inl h))
    (fun x h => .inr (.inr (arg x h))) (fun x h z => e.distinct x (.inr z) (arg x h))).trans e.inputs.peer

theorem savedTopic (e : Boundary c p s) : loadWord p (saved c p s) (c.input+48) = c.q.topic := by
  have arg (x : Word) (h : AtByte (c.input+48) 8 x) := argPart e (i:=48) (by decide) h
  refine (Delta.read e (editsDelta e) (fun x h => .inr (.inr (prepOwned e x h)))
    (fun x h => .inr (.inr (arg x h))) ?_).trans ?_
  · rintro x hx (z|z|z)
    · exact apart (p:=c.input) (i:=48) (j:=16) (by decide) (by decide) (by decide) hx z
    · exact apart (p:=c.input) (i:=48) (j:=24) (by decide) (by decide) (by decide) hx z
    exact apart (p:=c.input) (i:=48) (j:=56) (by decide) (by decide) (by decide) hx z
  exact (Delta.read e (spillDelta e) (fun _ h => .inr (.inl h))
    (fun x h => .inr (.inr (arg x h))) (fun x h z => e.distinct x (.inr z) (arg x h))).trans e.inputs.topic

theorem savedLength (e : Boundary c p s) : loadWord p (saved c p s) (c.input+56) = inner c.q := by
  have owned : ∀ x, AtByte (c.input+56) 8 x → c.owned x :=
    fun _ h => .inr (.inr (argPart e (i:=56) (by decide) h))
  rw [savedEq,sized,preserved e (w24 c) owned (fun _ h => apart (p:=c.input) (i:=56) (j:=24) (by decide) (by decide) (by decide) h),
    preserved e (w16 c) owned (fun _ h => apart (p:=c.input) (i:=56) (j:=16) (by decide) (by decide) (by decide) h)]
  exact (Delta.read e (spillDelta e) (fun _ h => .inr (.inl h))
    owned (fun x h z => e.distinct x (.inr z) (argPart e (i:=56) (by decide) h))).trans e.inputs.subscribe

theorem savedWants (e : Boundary c p s) : loadWord p (saved c p s) (c.input+64) = flag (wants c.q) := by
  have owned : ∀ x, AtByte (c.input+64) 8 x → c.owned x :=
    fun _ h => .inr (.inr (argPart e (i:=64) (by decide) h))
  rw [savedEq,sized,preserved e (w24 c) owned (fun _ h => apart (p:=c.input) (i:=64) (j:=24) (by decide) (by decide) (by decide) h),
    preserved e (w16 c) owned (fun _ h => apart (p:=c.input) (i:=64) (j:=16) (by decide) (by decide) (by decide) h)]
  exact (Delta.read e (spillDelta e) (fun _ h => .inr (.inl h))
    owned (fun x h z => e.distinct x (.inr z) (argPart e (i:=64) (by decide) h))).trans e.inputs.wantsBit

theorem savedSends (e : Boundary c p s) : loadWord p (saved c p s) (c.input+72) = flag (sends c.q) := by
  have owned : ∀ x, AtByte (c.input+72) 8 x → c.owned x :=
    fun _ h => .inr (.inr (argPart e (i:=72) (by decide) h))
  rw [savedEq,sized,preserved e (w24 c) owned (fun _ h => apart (p:=c.input) (i:=72) (j:=24) (by decide) (by decide) (by decide) h),
    preserved e (w16 c) owned (fun _ h => apart (p:=c.input) (i:=72) (j:=16) (by decide) (by decide) (by decide) h)]
  exact (Delta.read e (spillDelta e) (fun _ h => .inr (.inl h))
    owned (fun x h z => e.distinct x (.inr z) (argPart e (i:=72) (by decide) h))).trans e.inputs.sendsBit

theorem spilledLink (e : Boundary c p s) : loadWord p (spills c p s) c.frame = c.caller := by
  have f : ∀ x, AtByte c.frame 8 x → c.owned x :=
    fun _ h => .inr (.inl (framePart e (i:=0) (by decide) (by simpa [word,GSRpc.word,GSAlloc.word] using h)))
  have apart (i : Nat) (lo : 8 ≤ i) (hi : i+8 ≤ 40) : ∀ x, AtByte c.frame 8 x → ¬AtByte (c.frame+word i) 8 x :=
    fun _ h => GSRpc.separateWords (p:=c.frame) (i:=0) (j:=i) (by decide) hi (by omega)
      (by simpa [word,GSRpc.word,GSAlloc.word] using h)
  unfold spills
  rw [preserved e (.inl (.inr (.inr rfl))) f (apart 16 (by decide) (by decide)),
    preserved e (.inl (.inr (.inl rfl))) f (apart 8 (by decide) (by decide))]
  exact latest e _ (.inl (.inl rfl)) _


end Libp2p.GSSendSub.RISCV64
