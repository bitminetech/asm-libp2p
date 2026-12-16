import Proofs.GSPushRISCV64Control
noncomputable section
namespace Libp2p.GSPush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 reg31 put31 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem tagSlot (v : Valid c.q) : Cell c.state c.q c.record := by
  have g := peerCell v c.state 0 (by decide) (by decide)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at g
  exact g

theorem spillRead (e : Boundary c p s) {x : Address}
    (ok : x = c.slot ∨ Cell c.state c.q x) :
    loadWord p (spills c p s) x = loadWord p s x := by
  apply mapped_equal
  intro i hi
  change ((spills c p s).mem[(p.physical (address x i)).toNat]?).getD 0 = _
  unfold spills storeWord
  rw [ShellPollSet.RISCV64.patchWord_outside]
  · rfl
  intro j hj eq
  have same := e.injective _ _ (wordOwned e (.inr ok) _ hi) (.inr (.inl (frameByte e hj)))
    (eq.trans (e.contiguous _ (.inl rfl) _ hj).symm)
  rcases ok with rfl|⟨n,hn,rfl⟩
  · exact e.distinct _ (.inr (frameByte e hj)) (same ▸ slotByte e hi)
  exact e.disjoint _ (heapByte e hn hi) (same.symm ▸ frameByte e hj)

theorem fields (e : Boundary c p s) (mem : t.mem = (spills c p s).mem) :
    Inputs (loadWord p t) c.state c.input c.q := by
  have same : loadWord p t = loadWord p (spills c p s) := HeapFree.RISCV64.sameRead p mem
  rw [same]
  have h := e.inputs
  refine Inputs.mk (And.intro ?_ ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine Eq.trans ?_ h.heap.1
    apply mapped_equal
    intro j hj
    exact patchAway (t := s) e (.inl rfl) c.caller c.arg (fun _ z => .inr (.inr (.inl z))) _
      (region_contains_offset _ e.argValid j hj)
  · exact fun x hx => (spillRead e (x:=c.state+word x.1)
      (.inr ⟨x.1,HeapFree.totalSlots e.valid.heap x hx,rfl⟩)).trans (h.heap.2 x hx)
  · exact (spillRead e (.inl rfl)).trans h.peer
  · exact (spillRead e (.inr (tagSlot e.valid))).trans h.tag
  · exact (spillRead e (.inr (peerCell e.valid c.state 72 (by decide) (by decide)))).trans h.flags
  · exact (spillRead e (.inr (peerCell e.valid c.state 80 (by decide) (by decide)))).trans h.outbound
  · exact fun v => (spillRead e (.inr (headerCell e.valid c.state 1312 (by decide) (by decide)))).trans (h.table v)
  · exact fun v => (spillRead e (.inr (streamCell e.valid v c.state 104 (by decide) (by decide)))).trans (h.queued v)
  · exact fun v => (spillRead e (.inr (headerCell e.valid c.state 720 (by decide) (by decide)))).trans (h.limit v)
  · exact fun v => (spillRead e (.inr (streamCell e.valid v.1 c.state 96 (by decide) (by decide)))).trans (h.tail v)
  · exact fun v => (spillRead e (.inr (chunkCell e.valid c.state))).trans (h.length v)

def Probe (c : Call) (p : Mapping) (s t : Machine) (i : Fin 43) :=
  Live c p s t i ∧ t.regs.get? .x10 = some c.state ∧ t.regs.get? .x11 = some c.input ∧
  t.regs.get? .x2 = some c.frame ∧ t.mem = (spills c p s).mem

theorem storeEq {a v : Word} (p : Mapping) (mem : t.mem = s.mem) :
    (storeWord p t a v).mem = (storeWord p s a v).mem := by
  cases t; cases s; dsimp at mem; subst_vars; rfl

theorem footWrite (e : Boundary c p s) {a : Address} (ok : c.writable a) (val : Address)
    (h : Footprint c p s t) : Footprint c p s (storeWord p t a val) := by
  intro x out
  unfold storeWord
  rw [ShellPollSet.RISCV64.patchWord_outside]
  · exact h x out
  intro i hi eq
  exact out _ (wordOwned e ok _ hi) (eq.trans (e.contiguous _ ok i hi).symm)
end Libp2p.GSPush.RISCV64
