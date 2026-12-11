import Proofs.ShellSockaddrRISCV64Operands

namespace Libp2p.ShellSockaddr.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.ShellSize.RISCV64 (execute_andi)
open Libp2p.ShellRoom.RISCV64 (execute_or)
open Libp2p.VarintLength.RISCV64 (applyPeerWrites aligned_offset)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

def swappedPort (p : Address) : Address :=
  ((p >>> 8) &&& 255#64) ||| ((p &&& 255#64) <<< 8)

theorem swapped_port_low (p : Address) : (swappedPort p).setWidth 16 = networkPort p := by
  apply BitVec.eq_of_getLsbD_eq
  intro i fit
  have mask (j : Nat) (h : j < 64) : (255#64).getLsbD j = decide (j < 8) := by
    have finite : ∀ j : Fin 64, (255#64).getLsbD j.val = decide (j.val < 8) := by decide +kernel
    exact finite ⟨j, h⟩
  simp only [swappedPort, networkPort, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', mask i (by omega),
    mask (i - 8) (by omega)]
  by_cases h : i < 8
  · simp [h, fit, show i < 64 by omega, Nat.add_comm]
  · simp [h, fit, show i < 64 by omega, show i - 8 < 8 by omega]

theorem unsigned_word (v : Address) : extend_value false v = v := by
  change v.signExtend 64 = v
  simp

theorem computePort {p : Placement} {s : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (loaded : ImageMapped (p.view s) base) :
    ∃ t, Live p s t base input output length ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (sitePC base 7) ∧
      t.regs.get? .x5 = some (addressValue p s input).family ∧
      t.regs.get? .x6 = some (swappedPort (addressValue p s input).port) ∧
      Prefix p base input output length stop (List.range 7) s t := by
  let adr := addressValue p s input
  have h0 := Live.initial b loaded
  have pc0 : s.regs.get? .PC = some (sitePC base 0) := by simpa [sitePC, siteAt, sites] using b.atEntry
  let t1 := writeAdvanced base 0 s .x5 adr.family
  have step0 : ClosedSingle p base input output length stop 0 s t1 := by
    have step := closedLoad b h0 0 pc0 0 8 (.inr rfl) (by decide) (by decide) rfl (.Regidx 5) .x5 (by decide) rfl rfl (fun _ _ => rfl)
    simpa [t1, adr, addressValue, unsigned_word] using step
  have h1 := writeLive b h0 loaded 0 .x5 adr.family rfl (by decide)
  have pc1 : t1.regs.get? .PC = some (sitePC base 1) := next_written base 0 1 s .x5 _ (by decide)
  let t2 := writeAdvanced base 1 t1 .x6 adr.port
  have step1 : ClosedSingle p base input output length stop 1 t1 t2 := by
    have step := closedLoad b h1 1 pc1 8 8 (.inr rfl) (by decide) (by decide) rfl (.Regidx 6) .x6 (by decide) rfl rfl (fun _ _ => rfl)
    simpa [t2, adr, addressValue, unsigned_word] using step
  have h2 := writeLive b h1 loaded 1 .x6 adr.port rfl (by decide)
  have pc2 : t2.regs.get? .PC = some (sitePC base 2) := next_written base 1 2 t1 .x6 _ (by decide)
  let lo := adr.port &&& (255 : Address)
  let hi := adr.port >>> 8
  let t3 := writeAdvanced base 2 t2 .x7 lo
  have step2 : ClosedSingle p base input output length stop 2 t2 t3 := by
    apply closed_write b h2.stable h2.image 2 pc2 .x7 lo (by decide)
    intro m regs
    apply execute_andi (value := adr.port)
    · apply readX6
      rw [regs]
      simp (disch := decide) only [prepared, t2, writeAdvanced, finishAt, read_put, read_put_other]
    · rfl
  have h3 := writeLive b h2 loaded 2 .x7 lo rfl (by decide)
  have pc3 : t3.regs.get? .PC = some (sitePC base 3) := next_written base 2 3 t2 .x7 _ (by decide)
  let t4 := writeAdvanced base 3 t3 .x7 (lo <<< 8)
  have step3 : ClosedSingle p base input output length stop 3 t3 t4 := by
    apply closed_write b h3.stable h3.image 3 pc3 .x7 (lo <<< 8) (by decide)
    intro m regs
    apply executeShift true (word := lo)
    · apply readX7
      rw [regs]
      simp (disch := decide) only [prepared, t3, writeAdvanced, finishAt, read_put, read_put_other]
    · rfl
  have h4 := writeLive b h3 loaded 3 .x7 (lo <<< 8) rfl (by decide)
  have pc4 : t4.regs.get? .PC = some (sitePC base 4) := next_written base 3 4 t3 .x7 _ (by decide)
  let t5 := writeAdvanced base 4 t4 .x6 hi
  have step4 : ClosedSingle p base input output length stop 4 t4 t5 := by
    apply closed_write b h4.stable h4.image 4 pc4 .x6 hi (by decide)
    intro m regs
    apply executeShift false (word := adr.port)
    · apply readX6
      rw [regs]
      simp (disch := decide) only [prepared, t4, t3, t2, writeAdvanced, finishAt, read_put, read_put_other]
    · rfl
  have h5 := writeLive b h4 loaded 4 .x6 hi rfl (by decide)
  have pc5 : t5.regs.get? .PC = some (sitePC base 5) := next_written base 4 5 t4 .x6 _ (by decide)
  let t6 := writeAdvanced base 5 t5 .x6 (hi &&& 255)
  have step5 : ClosedSingle p base input output length stop 5 t5 t6 := by
    apply closed_write b h5.stable h5.image 5 pc5 .x6 (hi &&& 255) (by decide)
    intro m regs
    apply execute_andi (value := hi)
    · apply readX6
      rw [regs]
      simp (disch := decide) only [prepared, t5, writeAdvanced, finishAt, read_put, read_put_other]
    · rfl
  have h6 := writeLive b h5 loaded 5 .x6 (hi &&& 255) rfl (by decide)
  have pc6 : t6.regs.get? .PC = some (sitePC base 6) := next_written base 5 6 t5 .x6 _ (by decide)
  let t7 := writeAdvanced base 6 t6 .x6 (swappedPort adr.port)
  have step6 : ClosedSingle p base input output length stop 6 t6 t7 := by
    apply closed_write b h6.stable h6.image 6 pc6 .x6 (swappedPort adr.port) (by decide)
    intro m regs
    apply execute_or (x := hi &&& 255) (y := lo <<< 8)
    · apply readX6
      rw [regs]
      simp (disch := decide) only [prepared, t6, writeAdvanced, finishAt, read_put, read_put_other]
    · apply readX7
      rw [regs]
      simp (disch := decide) only [prepared, t6, t5, t4, writeAdvanced, finishAt, read_put, read_put_other]
    · rfl
  have h7 := writeLive b h6 loaded 6 .x6 (swappedPort adr.port) rfl (by decide)
  have pc7 : t7.regs.get? .PC = some (sitePC base 7) := next_written base 6 7 t6 .x6 _ (by decide)
  have family : t7.regs.get? .x5 = some adr.family := by
    simp (disch := decide) only [t7, t6, t5, t4, t3, t2, t1, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  have port : t7.regs.get? .x6 = some (swappedPort adr.port) := by
    simp (disch := decide) only [t7, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  exact ⟨t7, h7, rfl, pc7, family, port, single_cons h0 step0 (single_cons h1 step1
    (single_cons h2 step2 (single_cons h3 step3 (single_cons h4 step4 (single_cons h5 step5
      (single_cons h6 step6 Prefix.nil))))))⟩

end Libp2p.ShellSockaddr.RISCV64
