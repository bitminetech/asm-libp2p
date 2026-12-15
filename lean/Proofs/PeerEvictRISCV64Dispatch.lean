import Proofs.PeerEvictRISCV64Visit

noncomputable section
namespace Libp2p.PeerEvict.RISCV64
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



theorem selected_bound {q : Request} {k : Nat} (hit : selected q = some k) : k < q.count := by
  have opt : Best q 0 (selected q) := optimal q 0
  rw [hit,Best] at opt
  exact opt.2.1

theorem readShape (e : Boundary c p s) (mem : t.mem = (marked c p s).mem) :
    mappedBytes (p.view t) c.shape 8 = BitVec.ofNat 64 c.q.row.count := by
  have eq : p.view t = p.view (marked c p s) := by simp only [Placement.view,mem]
  rw [eq]
  apply Eq.trans _ e.fields.1
  apply mapped_equal
  intro i hi
  exact ((spillsAway e e.frameInput).trans (outAway e _ e.outputInput)) _
    (region_contains_offset _ e.argValid i (by change i < 16; omega))

structure Published (c : Call) (p : Mapping) (s t : Machine) : Prop where
  live : Live c p s t 19
  mem : t.mem = (marked c p s).mem
  sp : t.regs.get? .x2 = some c.frameBase
  shape : t.regs.get? .x10 = some c.shape
  rows : t.regs.get? .x11 = some c.rows
  peers : t.regs.get? .x12 = some c.peers
  best : t.regs.get? .x15 = some (result c.q)
  stride : t.regs.get? .x17 = some 184#64

def save (c : Call) := [event c.base 7,event c.base 18 (some (c.output,8))]

theorem publish (e : Boundary c p s) (h : Invariant c p s t 0) :
    ∃ u, Segment c.base c.caller t (save c) u ∧ Published c p s u := by
  have zero : t.regs.get? .x14 = some 0#64 := h.count
  have ex := branch7 e h.live zero
  simp only [if_pos rfl] at ex
  let t18 := redirect c.base 7 18 t
  obtain ⟨h7,l18⟩ := h.live.taken (j := 18) e ex
  have firstEdge : Recorded c (event c.base 7) t t18 := h7.recorded rfl
  have out : t18.regs.get? .x13 = some c.output :=
    (redirected _ _ _ _ _ (by decide) (by decide)).trans h.output
  have best : t18.regs.get? .x15 = some (result c.q) :=
    (redirected _ _ _ _ _ (by decide) (by decide)).trans h.best
  let t19 := storeAdvanced p c.base 18 t18 c.output (result c.q)
  obtain ⟨h18,l19⟩ := l18.store (j := 19) (word := result c.q) (ptr := c.output) (a := c.output) e
    (.Regidx 15) (.Regidx 13) 0 rfl (.inr rfl) e.outputAligned (BitVec.add_zero _)
    (reg13 _ _ ((prepare_read (by decide)).trans out))
    (reg15 _ _ ((prepare_read (by decide)).trans best)) rfl
  have lastEdge : Recorded c (event c.base 18 (some (c.output,8))) t18 t19 := by
    apply h18.recorded
    change event c.base 18 ((t18.regs.get? .x13).map (fun x => (x + 0#64,8))) = _
    rw [out]; simp
  refine ⟨t19,firstEdge (lastEdge (.done _)),l19,?_,?_,?_,?_,?_,?_,?_⟩
  · exact VarintLength.RISCV64.patchWord_mem_congr (prepared c.base 18 t18) (spills c p s)
      (p.physical c.output) (result c.q) h.mem
  all_goals rw [store_other _ _ _ _ _ _ _ (by decide) (by decide),redirected _ _ _ _ _ (by decide) (by decide)]
  all_goals first | exact h.sp | exact h.shape | exact h.rows | exact h.peers | exact h.best | exact h.stride

theorem absent (e : Boundary c p s) (h : Published c p s t) (miss : selected c.q = none) :
    ∃ u, Segment c.base c.caller t [event c.base 19] u ∧ Live c p s u 28 ∧
      u.regs.get? .x2 = some c.frameBase ∧ u.mem = (marked c p s).mem := by
  have flag : result c.q = 0#64 := by simp [result,miss,number]
  have ex := branch19 e h.live h.best
  simp only [if_pos flag] at ex
  obtain ⟨h19,l28⟩ := h.live.taken (j := 28) e ex
  exact ⟨_,(h19.recorded (data := none) rfl) (.done _),l28,
    (redirected _ _ _ _ _ (by decide) (by decide)).trans h.sp,h.mem⟩


end Libp2p.PeerEvict.RISCV64
