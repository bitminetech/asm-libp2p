import Proofs.StreamOpenRISCV64Literal
import Proofs.StreamOpenRISCV64Pack
import Proofs.StreamOpenRISCV64Ranges
noncomputable section
namespace Libp2p.StreamOpen.RISCV64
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



open SeenFind (AtByte)

variable {m n : Machine}


theorem stepRetire (e : Boundary c p s)  (l97 : Live c p s t 97) (mem : t.mem = (staged3 c p (abandoned c p s)).mem)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k10 : t.regs.get? .x10 = some (c.state))
    (k17 : t.regs.get? .x17 = some (nextPtr c p (abandoned c p s))) :
    ∃ u, Segment c.base c.caller t (retirePath c) u ∧ Stable p s u ∧ disposeArgs c p s u := by
  let m97 := t
  have ptr97 : m97.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m97,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k17,BitVec.add_zero] <;> rfl
  have val97 : m97.regs.get? .x17 = some (nextPtr c p (abandoned c p s)) := by
    simp (disch := decide) only [m97,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k17,BitVec.add_zero] <;> rfl
  let m98 := storeAdvanced p c.base 97 m97 (c.frame+96) (nextPtr c p (abandoned c p s))
  have ok97 : c.writable (c.frame+96) := (.inl ⟨96,by decide,by decide,rfl⟩ : c.writable (c.frame+96))
  obtain ⟨h97,l98⟩ := l97.store (j:=98) (word:=nextPtr c p (abandoned c p s)) (ptr:=c.frame) (a:=c.frame+96) e
    (.Regidx 17) (.Regidx 2) 96 rfl ok97 (alignWrite e ok97) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr97))
    (reg17 _ _ ((prepare_read (by decide)).trans val97)) rfl
  have r97 : Recorded c (event c.base 97 (some (c.frame+96,8))) m97 m98 := by
    apply h97.recorded
    change event c.base 97 ((m97.regs.get? .x2).map (fun y => (y + (96#64),8))) = _
    rw [ptr97]; rfl
  have src98 : m98.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m98,m97,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k17,BitVec.add_zero] <;> rfl
  have ex98 := Observed.RISCV64.execute_addi (prepared c.base 98 m98) _ (.Regidx 2) (.Regidx 11) 48 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src98)) (put11 _ _)
  let m99 := advanceRegister c.base 98 m98 .x11 (c.frame+48)
  obtain ⟨h98,l99⟩ := l98.writeReg (j:=99) e .x11 (c.frame+48) rfl (by decide) rfl ex98
  have r98 : Recorded c (event c.base 98) m98 m99 := h98.recorded rfl
  let m100 := enterDispose c.base m99
  obtain ⟨h99,stable⟩ := transferDispose e l99
  have r99 : Recorded c (event c.base 99) m99 m100 := h99.recorded rfl
  refine ⟨m100,r97 (r98 (r99 (.done _))),stable,⟨?_,?_,?_,?_,?_⟩,(storeEq mem (c.frame+96) (nextPtr c p (abandoned c p s)) p)⟩
  · exact read_put _ _ _
  · unfold m100 enterDispose
    rw [read_put_other _ _ _ _ (by decide),read_put,linkDispose]
  · simp (disch := decide) only [m100,m99,m98,m97,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k17,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m100,m99,m98,m97,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k17,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m100,m99,m98,m97,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k17,BitVec.add_zero] <;> rfl

end Libp2p.StreamOpen.RISCV64
