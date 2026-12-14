import Proofs.GossipInReadyRISCV64RecordSteps
import Requirements.GossipInReadyRISCV64Equal

noncomputable section
namespace Libp2p.GossipInReady.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord region_contains_offset)
open ShellPollSet.RISCV64 (patchWord_outside)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem stateWordSpan {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s) (o : Nat)
    (fit : o + 8 ≤ c.request.bytes) :
    Span c.state (address c.request.state o) 8 := by
  intro j hj
  unfold address
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact region_contains_offset c.state e.geometry.stateSpan _ (by change o+j < c.request.bytes; omega)

theorem stateWordsApart {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    (a b : Nat) (fitsA : a+8 ≤ c.request.bytes) (fitsB : b+8 ≤ c.request.bytes)
    (separate : a+8 ≤ b ∨ b+8 ≤ a) :
    ∀ i < 8, ∀ j < 8, p.physical (address (address c.request.state a) i) ≠
      p.physical (address (address c.request.state b) j) := by
  intro i hi j hj
  apply e.injectiveState _ _ (stateWordSpan e a fitsA i hi) (stateWordSpan e b fitsB j hj)
  intro same
  unfold address at same
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at same
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj c.request.state).mp same)
  have room := e.geometry.stateSpan
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a + i < 2^64),
    Nat.mod_eq_of_lt (by omega : b + j < 2^64)] at eq
  omega

variable {c : Call} {p : Mapping} {s t u : Machine}

def inboundWritten (c : Call) (p : Mapping) (s : Machine) :=
  patchWord (stage c p s 6) (p.physical c.request.inboundAddress) c.request.streamIndex

theorem refForm (c : Call) (p : Mapping) (s : Machine) :
    referenceMemory c p s = patchWord (inboundWritten c p s) (p.physical c.request.flagsAddress)
      (resetNegotiation (c.request.read c.request.flagsAddress)) := by
  simp only [referenceMemory,Input.updates,List.foldl_cons,List.foldl_nil,inboundWritten]

theorem apartFields (e : Entry c p s) :
    ∀ i < 8, ∀ j < 8, p.physical (address c.request.flagsAddress i) ≠
      p.physical (address c.request.inboundAddress j) :=
  stateWordsApart e _ _ (peerFieldsWithin e.geometry).1 (peerFieldsWithin e.geometry).2
    (Or.inl (by unfold peerFlagsField peerInboundField; omega))

theorem flagsOriginal (e : Entry c p s) (st : StateAt c p s t 6)
    (same : u.mem = (inboundWritten c p s).mem) :
    mappedBytes (p.view u) c.request.flagsAddress 8 = c.request.read c.request.flagsAddress := by
  have view : p.view u = p.view (inboundWritten c p s) := by simp only [Placement.view,same]
  have initial := st.state e (by decide) _ (peerFieldsWithin e.geometry).1
  rw [st.view] at initial
  rw [view, inboundWritten,e.unchanged (.inr (.inr rfl)) _ (apartFields e)]
  exact initial

theorem values (e : Entry c p s) (memory : t.mem = (referenceMemory c p s).mem) :
    mappedBytes (p.view t) c.request.inboundAddress 8 = c.request.streamIndex ∧
    mappedBytes (p.view t) c.request.flagsAddress 8 = resetNegotiation (c.request.read c.request.flagsAddress) := by
  have view : p.view t = p.view (referenceMemory c p s) := by simp only [Placement.view,memory]
  rw [view, refForm]
  refine ⟨?_,MplexHeader.RISCV64.mapped_saved_word _ _ _ _ (e.contiguous _ (.inr (.inl rfl)))⟩
  rw [e.unchanged (a := c.request.flagsAddress) (b := c.request.inboundAddress) (.inr (.inl rfl)) _
    (fun i hi j hj => (apartFields e j hj i hi).symm)]
  exact MplexHeader.RISCV64.mapped_saved_word _ _ _ _ (e.contiguous _ (.inr (.inr rfl)))

theorem savedReturn (e : Entry c p s) (st : StateAt c p s t 6)
    (memory : u.mem = (referenceMemory c p s).mem) :
    mappedBytes (p.view u) (c.slot 0) 8 = c.returnPC := by
  have view : p.view u = p.view (referenceMemory c p s) := by simp only [Placement.view,memory]
  have initial := st.word e (by decide) 0 (by decide)
  rw [st.view] at initial
  rw [view,refForm,e.unchanged (a := c.request.flagsAddress) (b := c.slot 0) (.inr (.inl rfl)) _
      (fun i hi j hj => e.frameState _ (slotSpan e 0 i hi) _ (stateSpan e (peerFieldsWithin e.geometry).1 j hj)),
    inboundWritten,e.unchanged (a := c.request.inboundAddress) (b := c.slot 0) (.inr (.inr rfl)) _
      (fun i hi j hj => e.frameState _ (slotSpan e 0 i hi) _ (stateSpan e (peerFieldsWithin e.geometry).2 j hj))]
  exact initial

theorem referenceOutside (e : Entry c p s) (a : Address) (stack : OutsideFrame c p a)
    (state : ∀ b, c.state.Contains b → p.physical b ≠ a) :
    (referenceMemory c p s).mem[a.toNat]? = s.mem[a.toNat]? := by
  have write (m : Machine) (b v : Address) (allowed : c.writable b) :
      (patchWord m (p.physical b) v).mem[a.toNat]? = m.mem[a.toNat]? := by
    apply patchWord_outside
    intro i hi
    change a ≠ address (p.physical b) i
    rw [← e.contiguous _ allowed i hi]
    rcases e.writableSpan allowed with frame | body
    · exact (stack _ (frame i hi)).symm
    · exact (state _ (body i hi)).symm
  rw [refForm,write _ _ _ (.inr (.inl rfl)),inboundWritten,write _ _ _ (.inr (.inr rfl))]
  suffices ∀ n ≤ 6, (stage c p s n).mem[a.toNat]? = s.mem[a.toNat]? from this 6 (by decide)
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro bound
    rw [stage, write _ _ _ (slotSafe c ⟨n,by omega⟩)]
    exact ih (by omega)

end Libp2p.GossipInReady.RISCV64
