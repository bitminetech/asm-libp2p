import Proofs.ObservedRISCV64
import Proofs.QFinNotifyRISCV64Ready
noncomputable section
namespace Libp2p.QFinNotify.RISCV64
open Libp2p.StreamRemoteFin hiding word
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem commit (e : Boundary c p s) {m : Machine} (d : Ready c p s t 31 (updated c.q) m) :
    ∃ u, Segment c.base c.caller t [event c.base 31 (some (c.state+24,8))] u ∧
      Ready c p s u 32 (updated c.q) (storeWord p m (c.state+24) (updated c.q)) := by
  let t31 := t
  have l31 := d.live
  let t32 := storeAdvanced p c.base 31 t31 (c.state+24) (updated c.q)
  obtain ⟨h31,l32⟩ := l31.store (j:=32) (ptr:=c.state) (a:=c.state+24) (word:=updated c.q) e
    (.Regidx 13) (.Regidx 10) 24 rfl (.inl rfl) (aligned_offset _ 24 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans d.st))
    (reg13 _ _ ((prepare_read (by decide)).trans d.flags)) rfl
  have edge31 : Recorded c (event c.base 31 (some (c.state+24,8))) t31 t32 := by
    apply h31.recorded
    change event c.base 31 ((t31.regs.get? .x10).map (fun x => (x + 24#64,8))) = _
    rw [d.st]; rfl
  have r10at32 : t32.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t32,advance_other,proceeded,redirected,store_other]
    exact d.st
  have r11at32 : t32.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t32,advance_other,proceeded,redirected,store_other]
    exact d.out
  have r13at32 : t32.regs.get? .x13 = some (updated c.q) := by
    simp (disch := decide) only [t32,advance_other,proceeded,redirected,store_other]
    exact d.flags
  have mem31 := storeEq (t:=t31) d.mem (c.state+24) (updated c.q) p
  refine ⟨t32,?_,l32,r10at32,r11at32,by intro bad;exact False.elim ((by decide : ¬(32 : Fin 36).val < 25) bad),r13at32,mem31⟩
  exact edge31 (.done _)

end Libp2p.QFinNotify.RISCV64
