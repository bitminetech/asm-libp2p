import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.OnTopicParamsRISCV64Branch

noncomputable section
namespace Libp2p.OnTopicParams.RISCV64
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



variable {i j : Fin 38}


theorem branch1 (e : Boundary c p s) (l : Live c p s t 1) {x : Address}
    (left : t.regs.get? .x17 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 1 t
    (executeScalar (siteAt 1).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 27) else m) := by
  let m := prepared c.base 1 t
  have cur : m.regs.get? .PC = some (sitePC c.base 1) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 1 + sign_extend (m := 64) (104#13) = sitePC c.base 27 := by
    change c.base + 4#64 + (104#64) = c.base + 108#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 27) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 108 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg17 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 17) (.Regidx 5) false x y _ _ (104#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test] using ex

theorem branch6 (e : Boundary c p s) (l : Live c p s t 6) {x : Address}
    (left : t.regs.get? .x17 = some x) {y : Address} (right : t.regs.get? .x14 = some y) :
    let m := prepared c.base 6 t
    (executeScalar (siteAt 6).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 34) else m) := by
  let m := prepared c.base 6 t
  have cur : m.regs.get? .PC = some (sitePC c.base 6) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 6 + sign_extend (m := 64) (112#13) = sitePC c.base 34 := by
    change c.base + 24#64 + (112#64) = c.base + 136#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 34) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 136 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg17 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg14 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 17) (.Regidx 14) true x y _ _ (112#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test] using ex

theorem branch8 (e : Boundary c p s) (l : Live c p s t 8) {x : Address}
    (left : t.regs.get? .x5 = some x) :
    let m := prepared c.base 8 t
    (executeScalar (siteAt 8).scalar).run m = .ok (.Retire_Success ())
      (if x = 0 then put m .nextPC (sitePC c.base 12) else m) := by
  let m := prepared c.base 8 t
  have cur : m.regs.get? .PC = some (sitePC c.base 8) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 8 + sign_extend (m := 64) (16#13) = sitePC c.base 12 := by
    change c.base + 32#64 + (16#64) = c.base + 48#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 12) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 48 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  have ex := IdxFind.RISCV64.branch m (.Regidx 5) (.Regidx 0) true x 0 _ _ (16#13)
    cur lhs rfl dest aligned (e.profile _ prep).1
  by_cases test : x = 0 <;> simpa [test] using ex

theorem branch25 (e : Boundary c p s) (l : Live c p s t 25) {x : Address}
    (left : t.regs.get? .x5 = some x) {y : Address} (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 25 t
    (executeScalar (siteAt 25).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 20) else m) := by
  let m := prepared c.base 25 t
  have cur : m.regs.get? .PC = some (sitePC c.base 25) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 25 + sign_extend (m := 64) (-20#13) = sitePC c.base 20 := by
    change c.base + 100#64 + (-20#64) = c.base + 80#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 20) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 80 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 5) (.Regidx 6) false x y _ _ (-20#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test] using ex

private theorem execute_jump11 (s : Machine) (pc next target : Address)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (destination : pc + (-20) = target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL (-20) (.Regidx 0)).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have zr (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  have sign : sign_extend (m := 64) (-20 : BitVec 21) = -20 := rfl
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC, sign,
    destination, Discv5.RISCV64.LinuxRAM.permit_jump s _ aligned compressed, zr]


theorem jump11 (e : Boundary c p s) (l : Live c p s t 11) :
    (executeScalar (siteAt 11).scalar).run (prepared c.base 11 t) = .ok (.Retire_Success ())
      (put (prepared c.base 11 t) .nextPC (sitePC c.base 6)) := by
  have cur : (prepared c.base 11 t).regs.get? .PC = some (sitePC c.base 11) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 11 + (-20) = sitePC c.base 6 := by
    change c.base + 44#64 + (-20#64) = c.base + 24#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump11 _ _ _ _ cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 24 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

private theorem execute_jump26 (s : Machine) (pc next target : Address)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (destination : pc + (36) = target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL (36) (.Regidx 0)).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have zr (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  have sign : sign_extend (m := 64) (36 : BitVec 21) = 36 := rfl
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC, sign,
    destination, Discv5.RISCV64.LinuxRAM.permit_jump s _ aligned compressed, zr]


theorem jump26 (e : Boundary c p s) (l : Live c p s t 26) :
    (executeScalar (siteAt 26).scalar).run (prepared c.base 26 t) = .ok (.Retire_Success ())
      (put (prepared c.base 26 t) .nextPC (sitePC c.base 35)) := by
  have cur : (prepared c.base 26 t).regs.get? .PC = some (sitePC c.base 26) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 26 + (36) = sitePC c.base 35 := by
    change c.base + 104#64 + (36#64) = c.base + 140#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump26 _ _ _ _ cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 140 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1


private theorem execute_jump33 (s : Machine) (pc next target : Address)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (destination : pc + (-56) = target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL (-56) (.Regidx 0)).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have zr (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  have sign : sign_extend (m := 64) (-56 : BitVec 21) = -56 := rfl
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC, sign,
    destination, Discv5.RISCV64.LinuxRAM.permit_jump s _ aligned compressed, zr]


theorem jump33 (e : Boundary c p s) (l : Live c p s t 33) :
    (executeScalar (siteAt 33).scalar).run (prepared c.base 33 t) = .ok (.Retire_Success ())
      (put (prepared c.base 33 t) .nextPC (sitePC c.base 19)) := by
  have cur : (prepared c.base 33 t).regs.get? .PC = some (sitePC c.base 33) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 33 + (-56) = sitePC c.base 19 := by
    change c.base + 132#64 + (-56#64) = c.base + 76#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump33 _ _ _ _ cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 76 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

end Libp2p.OnTopicParams.RISCV64
