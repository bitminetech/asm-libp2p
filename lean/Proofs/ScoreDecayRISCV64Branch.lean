import Proofs.SlotRISCV64Steps
import Proofs.GossipOutReadyRISCV64Flags
import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.ScoreDecayRISCV64Transfer
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.ScoreDecay.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem branch14 (e : Boundary c p s) (l : Live c p s t 14) {x : Address}
    (left : t.regs.get? .x19 = some x) :
    let m := prepared c.base 14 t
    (executeScalar (siteAt 14).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 60) else m) := by
  let m := prepared c.base 14 t
  have cur : m.regs.get? .PC = some (sitePC c.base 14) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 14 + sign_extend (m := 64) (184#13) = sitePC c.base 60 := by
    change c.base + 56#64 + (184#64) = c.base + 240#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 60) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 240 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg19 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 19) (.Regidx 0)
    (184#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch17 (e : Boundary c p s) (l : Live c p s t 17) {x : Address}
    (left : t.regs.get? .x5 = some x) :
    let m := prepared c.base 17 t
    (executeScalar (siteAt 17).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 54) else m) := by
  let m := prepared c.base 17 t
  have cur : m.regs.get? .PC = some (sitePC c.base 17) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 17 + sign_extend (m := 64) (148#13) = sitePC c.base 54 := by
    change c.base + 68#64 + (148#64) = c.base + 216#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 54) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 216 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 5) (.Regidx 0)
    (148#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch21 (e : Boundary c p s) (l : Live c p s t 21) {x : Address}
    (left : t.regs.get? .x21 = some x) :
    let m := prepared c.base 21 t
    (executeScalar (siteAt 21).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 49) else m) := by
  let m := prepared c.base 21 t
  have cur : m.regs.get? .PC = some (sitePC c.base 21) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 21 + sign_extend (m := 64) (112#13) = sitePC c.base 49 := by
    change c.base + 84#64 + (112#64) = c.base + 196#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 49) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 196 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg21 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 21) (.Regidx 0)
    (112#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch23 (e : Boundary c p s) (l : Live c p s t 23) {x : Address}
    (left : t.regs.get? .x5 = some x) :
    let m := prepared c.base 23 t
    (executeScalar (siteAt 23).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 45) else m) := by
  let m := prepared c.base 23 t
  have cur : m.regs.get? .PC = some (sitePC c.base 23) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 23 + sign_extend (m := 64) (88#13) = sitePC c.base 45 := by
    change c.base + 92#64 + (88#64) = c.base + 180#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 45) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 180 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 5) (.Regidx 0)
    (88#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch26 (e : Boundary c p s) (l : Live c p s t 26) {x : Address}
    (left : t.regs.get? .x5 = some x) :
    let m := prepared c.base 26 t
    (executeScalar (siteAt 26).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 45) else m) := by
  let m := prepared c.base 26 t
  have cur : m.regs.get? .PC = some (sitePC c.base 26) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 26 + sign_extend (m := 64) (76#13) = sitePC c.base 45 := by
    change c.base + 104#64 + (76#64) = c.base + 180#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 45) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 180 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 5) (.Regidx 0)
    (76#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch28 (e : Boundary c p s) (l : Live c p s t 28) {x : Address}
    (left : t.regs.get? .x5 = some x) :
    let m := prepared c.base 28 t
    (executeScalar (siteAt 28).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 45) else m) := by
  let m := prepared c.base 28 t
  have cur : m.regs.get? .PC = some (sitePC c.base 28) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 28 + sign_extend (m := 64) (68#13) = sitePC c.base 45 := by
    change c.base + 112#64 + (68#64) = c.base + 180#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 45) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 180 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 5) (.Regidx 0)
    (68#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem jump48 (e : Boundary c p s) (l : Live c p s t 48) :
    InstructionEdge c 48 t (redirect c.base 48 21 t) ∧ Live c p s (redirect c.base 48 21 t) 21 := by
  let m := prepared c.base 48 t
  have cur : m.regs.get? .PC = some (sitePC c.base 48) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 48 + sign_extend (m := 64) (2097044#21) = sitePC c.base 21 := by
    change c.base + 192#64 + (18446744073709551508#64) = c.base + 84#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 21) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 84 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 48)
    (sequentialTarget c.base 48) _ (2097044#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)

theorem jump53 (e : Boundary c p s) (l : Live c p s t 53) :
    InstructionEdge c 53 t (redirect c.base 53 57 t) ∧ Live c p s (redirect c.base 53 57 t) 57 := by
  let m := prepared c.base 53 t
  have cur : m.regs.get? .PC = some (sitePC c.base 53) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 53 + sign_extend (m := 64) (16#21) = sitePC c.base 57 := by
    change c.base + 212#64 + (16#64) = c.base + 228#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 57) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 228 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 53)
    (sequentialTarget c.base 53) _ (16#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)

theorem jump59 (e : Boundary c p s) (l : Live c p s t 59) :
    InstructionEdge c 59 t (redirect c.base 59 14 t) ∧ Live c p s (redirect c.base 59 14 t) 14 := by
  let m := prepared c.base 59 t
  have cur : m.regs.get? .PC = some (sitePC c.base 59) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 59 + sign_extend (m := 64) (2096972#21) = sitePC c.base 14 := by
    change c.base + 236#64 + (18446744073709551436#64) = c.base + 56#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 14) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 56 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 59)
    (sequentialTarget c.base 59) _ (2096972#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)


end Libp2p.ScoreDecay.RISCV64
