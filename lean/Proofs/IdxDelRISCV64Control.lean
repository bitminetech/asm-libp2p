import Proofs.IdxDelRISCV64Loads
import Proofs.IdxDelRISCV64Intact
noncomputable section
namespace Libp2p.IdxDel.RISCV64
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



theorem branch20 (e : Boundary c p s) (l : Live c p s t 20) {x : Address}
    (left : t.regs.get? .x7 = some x) :
    let m := prepared c.base 20 t
    (executeScalar (siteAt 20).scalar).run m = .ok (.Retire_Success ())
      (if x = 0 then put m .nextPC (sitePC c.base 27) else m) := by
  let m := prepared c.base 20 t
  have cur : m.regs.get? .PC = some (sitePC c.base 20) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 20 + sign_extend (m := 64) (28#13) = sitePC c.base 27 := by
    change c.base + 80#64 + (28#64) = c.base + 108#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 27) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 108 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg7 m _ ((prepare_read (by decide)).trans left)
  have ex := IdxFind.RISCV64.branch m (.Regidx 7) (.Regidx 0) true x 0 _ _ (28#13)
    cur lhs rfl dest aligned (e.profile _ prep).1
  by_cases test : x = 0 <;> simpa [test] using ex

theorem branch38 (e : Boundary c p s) (l : Live c p s t 38) {x : Address}
    (left : t.regs.get? .x7 = some x) :
    let m := prepared c.base 38 t
    (executeScalar (siteAt 38).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0 then put m .nextPC (sitePC c.base 29) else m) := by
  let m := prepared c.base 38 t
  have cur : m.regs.get? .PC = some (sitePC c.base 38) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 38 + sign_extend (m := 64) (-36#13) = sitePC c.base 29 := by
    change c.base + 152#64 + (-36#64) = c.base + 116#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 29) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 116 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg7 m _ ((prepare_read (by decide)).trans left)
  have ex := IdxFind.RISCV64.branch m (.Regidx 7) (.Regidx 0) false x 0 _ _ (-36#13)
    cur lhs rfl dest aligned (e.profile _ prep).1
  by_cases test : x = 0 <;> simpa [test] using ex

theorem branch39 (e : Boundary c p s) (l : Live c p s t 39) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x13 = some y) :
    let m := prepared c.base 39 t
    (executeScalar (siteAt 39).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 53) else m) := by
  let m := prepared c.base 39 t
  have cur : m.regs.get? .PC = some (sitePC c.base 39) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 39 + sign_extend (m := 64) (56#13) = sitePC c.base 53 := by
    change c.base + 156#64 + (56#64) = c.base + 212#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 53) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 212 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg13 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 13) false x y _ _ (56#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test] using ex

theorem branch44 (e : Boundary c p s) (l : Live c p s t 44) {x : Address}
    (left : t.regs.get? .x5 = some x) :
    let m := prepared c.base 44 t
    (executeScalar (siteAt 44).scalar).run m = .ok (.Retire_Success ())
      (if x = 0 then put m .nextPC (sitePC c.base 65) else m) := by
  let m := prepared c.base 44 t
  have cur : m.regs.get? .PC = some (sitePC c.base 44) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 44 + sign_extend (m := 64) (84#13) = sitePC c.base 65 := by
    change c.base + 176#64 + (84#64) = c.base + 260#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 65) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 260 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  have ex := IdxFind.RISCV64.branch m (.Regidx 5) (.Regidx 0) true x 0 _ _ (84#13)
    cur lhs rfl dest aligned (e.profile _ prep).1
  by_cases test : x = 0 <;> simpa [test] using ex

theorem branch46 (e : Boundary c p s) (l : Live c p s t 46) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x13 = some y) :
    let m := prepared c.base 46 t
    (executeScalar (siteAt 46).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 5) else m) := by
  let m := prepared c.base 46 t
  have cur : m.regs.get? .PC = some (sitePC c.base 46) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 46 + sign_extend (m := 64) (-164#13) = sitePC c.base 5 := by
    change c.base + 184#64 + (-164#64) = c.base + 20#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 5) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 20 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg13 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 13) false x y _ _ (-164#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test] using ex

theorem branch47 (e : Boundary c p s) (l : Live c p s t 47) {x : Address}
    (left : t.regs.get? .x5 = some x) {y : Address} (right : t.regs.get? .x14 = some y) :
    let m := prepared c.base 47 t
    (executeScalar (siteAt 47).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 49) else m) := by
  let m := prepared c.base 47 t
  have cur : m.regs.get? .PC = some (sitePC c.base 47) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 47 + sign_extend (m := 64) (8#13) = sitePC c.base 49 := by
    change c.base + 188#64 + (8#64) = c.base + 196#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 49) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 196 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg14 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 5) (.Regidx 14) false x y _ _ (8#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test] using ex

theorem branch50 (e : Boundary c p s) (l : Live c p s t 50) {x : Address}
    (left : t.regs.get? .x17 = some x) {y : Address} (right : t.regs.get? .x13 = some y) :
    let m := prepared c.base 50 t
    (executeScalar (siteAt 50).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 41) else m) := by
  let m := prepared c.base 50 t
  have cur : m.regs.get? .PC = some (sitePC c.base 50) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 50 + sign_extend (m := 64) (-36#13) = sitePC c.base 41 := by
    change c.base + 200#64 + (-36#64) = c.base + 164#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 41) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 164 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg17 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg13 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ x y (.Regidx 17) (.Regidx 13) (-36#13) _
    cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch53 (e : Boundary c p s) (l : Live c p s t 53) {x : Address}
    (left : t.regs.get? .x17 = some x) {y : Address} (right : t.regs.get? .x16 = some y) :
    let m := prepared c.base 53 t
    (executeScalar (siteAt 53).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 57) else m) := by
  let m := prepared c.base 53 t
  have cur : m.regs.get? .PC = some (sitePC c.base 53) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 53 + sign_extend (m := 64) (16#13) = sitePC c.base 57 := by
    change c.base + 212#64 + (16#64) = c.base + 228#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 57) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 228 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg17 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg16 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ x y (.Regidx 17) (.Regidx 16) (16#13) _
    cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch54 (e : Boundary c p s) (l : Live c p s t 54) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 54 t
    (executeScalar (siteAt 54).scalar).run m = .ok (.Retire_Success ())
      (if y.toNat ≤ x.toNat then put m .nextPC (sitePC c.base 59) else m) := by
  let m := prepared c.base 54 t
  have cur : m.regs.get? .PC = some (sitePC c.base 54) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 54 + sign_extend (m := 64) (20#13) = sitePC c.base 59 := by
    change c.base + 216#64 + (20#64) = c.base + 236#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 59) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 236 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bgeu m _ x y (.Regidx 16) (.Regidx 6) (20#13) _
    cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch55 (e : Boundary c p s) (l : Live c p s t 55) {x : Address}
    (left : t.regs.get? .x17 = some x) {y : Address} (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 55 t
    (executeScalar (siteAt 55).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 59) else m) := by
  let m := prepared c.base 55 t
  have cur : m.regs.get? .PC = some (sitePC c.base 55) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 55 + sign_extend (m := 64) (16#13) = sitePC c.base 59 := by
    change c.base + 220#64 + (16#64) = c.base + 236#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 59) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 236 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg17 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ x y (.Regidx 17) (.Regidx 6) (16#13) _
    cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch57 (e : Boundary c p s) (l : Live c p s t 57) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 57 t
    (executeScalar (siteAt 57).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 49) else m) := by
  let m := prepared c.base 57 t
  have cur : m.regs.get? .PC = some (sitePC c.base 57) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 57 + sign_extend (m := 64) (-32#13) = sitePC c.base 49 := by
    change c.base + 228#64 + (-32#64) = c.base + 196#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 49) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 196 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ x y (.Regidx 16) (.Regidx 6) (-32#13) _
    cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch58 (e : Boundary c p s) (l : Live c p s t 58) {x : Address}
    (left : t.regs.get? .x17 = some x) {y : Address} (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 58 t
    (executeScalar (siteAt 58).scalar).run m = .ok (.Retire_Success ())
      (if y.toNat ≤ x.toNat then put m .nextPC (sitePC c.base 49) else m) := by
  let m := prepared c.base 58 t
  have cur : m.regs.get? .PC = some (sitePC c.base 58) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 58 + sign_extend (m := 64) (-36#13) = sitePC c.base 49 := by
    change c.base + 232#64 + (-36#64) = c.base + 196#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 49) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 196 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg17 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bgeu m _ x y (.Regidx 17) (.Regidx 6) (-36#13) _
    cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch65 (e : Boundary c p s) (l : Live c p s t 65) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x13 = some y) :
    let m := prepared c.base 65 t
    (executeScalar (siteAt 65).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 69) else m) := by
  let m := prepared c.base 65 t
  have cur : m.regs.get? .PC = some (sitePC c.base 65) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 65 + sign_extend (m := 64) (16#13) = sitePC c.base 69 := by
    change c.base + 260#64 + (16#64) = c.base + 276#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 69) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 276 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg13 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 13) true x y _ _ (16#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test] using ex

private theorem execute_jump26 (s : Machine) (pc next target : Address)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (destination : pc + (-24) = target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL (-24) (.Regidx 0)).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have zr (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  have sign : sign_extend (m := 64) (-24 : BitVec 21) = -24 := rfl
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC, sign,
    destination, Discv5.RISCV64.LinuxRAM.permit_jump s _ aligned compressed, zr]


theorem jump26 (e : Boundary c p s) (l : Live c p s t 26) :
    (executeScalar (siteAt 26).scalar).run (prepared c.base 26 t) = .ok (.Retire_Success ())
      (put (prepared c.base 26 t) .nextPC (sitePC c.base 20)) := by
  have cur : (prepared c.base 26 t).regs.get? .PC = some (sitePC c.base 26) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 26 + (-24) = sitePC c.base 20 := by
    change c.base + 104#64 + (-24#64) = c.base + 80#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump26 _ _ _ _ cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 80 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

private theorem execute_jump52 (s : Machine) (pc next target : Address)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (destination : pc + (-44) = target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL (-44) (.Regidx 0)).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have zr (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  have sign : sign_extend (m := 64) (-44 : BitVec 21) = -44 := rfl
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC, sign,
    destination, Discv5.RISCV64.LinuxRAM.permit_jump s _ aligned compressed, zr]


theorem jump52 (e : Boundary c p s) (l : Live c p s t 52) :
    (executeScalar (siteAt 52).scalar).run (prepared c.base 52 t) = .ok (.Retire_Success ())
      (put (prepared c.base 52 t) .nextPC (sitePC c.base 41)) := by
  have cur : (prepared c.base 52 t).regs.get? .PC = some (sitePC c.base 52) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 52 + (-44) = sitePC c.base 41 := by
    change c.base + 208#64 + (-44#64) = c.base + 164#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump52 _ _ _ _ cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 164 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

private theorem execute_jump56 (s : Machine) (pc next target : Address)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (destination : pc + (-28) = target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL (-28) (.Regidx 0)).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have zr (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  have sign : sign_extend (m := 64) (-28 : BitVec 21) = -28 := rfl
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC, sign,
    destination, Discv5.RISCV64.LinuxRAM.permit_jump s _ aligned compressed, zr]


theorem jump56 (e : Boundary c p s) (l : Live c p s t 56) :
    (executeScalar (siteAt 56).scalar).run (prepared c.base 56 t) = .ok (.Retire_Success ())
      (put (prepared c.base 56 t) .nextPC (sitePC c.base 49)) := by
  have cur : (prepared c.base 56 t).regs.get? .PC = some (sitePC c.base 56) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 56 + (-28) = sitePC c.base 49 := by
    change c.base + 224#64 + (-28#64) = c.base + 196#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump56 _ _ _ _ cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 196 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

private theorem execute_jump64 (s : Machine) (pc next target : Address)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (destination : pc + (-60) = target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL (-60) (.Regidx 0)).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have zr (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  have sign : sign_extend (m := 64) (-60 : BitVec 21) = -60 := rfl
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC, sign,
    destination, Discv5.RISCV64.LinuxRAM.permit_jump s _ aligned compressed, zr]


theorem jump64 (e : Boundary c p s) (l : Live c p s t 64) :
    (executeScalar (siteAt 64).scalar).run (prepared c.base 64 t) = .ok (.Retire_Success ())
      (put (prepared c.base 64 t) .nextPC (sitePC c.base 49)) := by
  have cur : (prepared c.base 64 t).regs.get? .PC = some (sitePC c.base 64) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 64 + (-60) = sitePC c.base 49 := by
    change c.base + 256#64 + (-60#64) = c.base + 196#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump64 _ _ _ _ cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 196 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

end Libp2p.IdxDel.RISCV64
