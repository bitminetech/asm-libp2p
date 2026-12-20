import Proofs.PeerScoreRISCV64Division
import Proofs.ScoreMeshLeaveRISCV64Compare
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}


structure Temporaries (t u : Machine) : Prop where
  mem : u.mem = t.mem
  gpr : ∀ r, integer r → r ∉ [Register.x5,.x6,.x7,.x28,.x29,.x30,.x31] → u.regs.get? r = t.regs.get? r

theorem Changed.temps {r : Register} (k : Changed t u r)
    (ok : r ∈ [Register.x5,.x6,.x7,.x28,.x29,.x30,.x31]) : Temporaries t u :=
  ⟨k.mem,fun a h n => k.gpr a h (fun eq => n (eq.symm ▸ ok))⟩

theorem Scratch.temps (k : Scratch t u) : Temporaries t u := by
  refine ⟨k.mem,fun a h n => k.gpr a h ?_⟩
  simp at n ⊢
  exact ⟨n.1,n.2.2.2.2.2⟩

theorem Temporaries.trans {v : Machine} (k : Temporaries t u) (q : Temporaries u v) : Temporaries t v :=
  ⟨q.mem.trans k.mem, fun r h n => (q.gpr r h n).trans (k.gpr r h n)⟩

theorem ld16 (e : Boundary c p s) (l : Live c p s t 16) (f : File) {base x : Word}
    (ptr : t.regs.get? .x12 = some base) (arg : Operand c p t (base + 0) x) :
    ∃ u, Segment c.base c.caller t f [event c.base 16 (some (base + 0,8))] u f ∧
      Live c p s u 17 ∧ Changed t u .x21 ∧ u.regs.get? .x21 = some x := by
  refine l.wordLoad e f (.Regidx 12) (.Regidx 21) 0 .x21 (fun v => v) arg rfl (ptr:=base) rfl
    (IdxFind.RISCV64.reg12 _ _ ((prepare_read (by decide)).trans ptr))
    YamuxEmit.RISCV64.put21 rfl (by decide) (by decide) ?_ rfl
  change (⟨_,_,(t.regs.get? .x12).map fun v => (v + 0,8)⟩ : Observation) = _
  rw [ptr]
  rfl

theorem ld20 (e : Boundary c p s) (l : Live c p s t 20) (f : File) {base x : Word}
    (ptr : t.regs.get? .x25 = some base) (arg : Operand c p t (base + 920) x) :
    ∃ u, Segment c.base c.caller t f [event c.base 20 (some (base + 920,8))] u f ∧
      Live c p s u 21 ∧ Changed t u .x5 ∧ u.regs.get? .x5 = some x := by
  refine l.wordLoad e f (.Regidx 25) (.Regidx 5) 920 .x5 (fun v => v) arg rfl (ptr:=base) rfl
    (YamuxEmit.RISCV64.reg25 _ _ ((prepare_read (by decide)).trans ptr))
    IdxFind.RISCV64.put5 rfl (by decide) (by decide) ?_ rfl
  change (⟨_,_,(t.regs.get? .x25).map fun v => (v + 920,8)⟩ : Observation) = _
  rw [ptr]
  rfl

theorem ld31 (e : Boundary c p s) (l : Live c p s t 31) (f : File) {base x : Word}
    (ptr : t.regs.get? .x25 = some base) (arg : Operand c p t (base + 1352) x) :
    ∃ u, Segment c.base c.caller t f [event c.base 31 (some (base + 1352,8))] u f ∧
      Live c p s u 32 ∧ Changed t u .x20 ∧ u.regs.get? .x20 = some x := by
  refine l.wordLoad e f (.Regidx 25) (.Regidx 20) 1352 .x20 (fun v => v) arg rfl (ptr:=base) rfl
    (YamuxEmit.RISCV64.reg25 _ _ ((prepare_read (by decide)).trans ptr))
    YamuxEmit.RISCV64.put20 rfl (by decide) (by decide) ?_ rfl
  change (⟨_,_,(t.regs.get? .x25).map fun v => (v + 1352,8)⟩ : Observation) = _
  rw [ptr]
  rfl

theorem ld58 (e : Boundary c p s) (l : Live c p s t 58) (f : File) {base x : Word}
    (ptr : t.regs.get? .x23 = some base) (arg : Operand c p t (base + 0) x) :
    ∃ u, Segment c.base c.caller t f [event c.base 58 (some (base + 0,8))] u f ∧
      Live c p s u 59 ∧ Changed t u .x5 ∧ u.regs.get? .x5 = some x := by
  refine l.wordLoad e f (.Regidx 23) (.Regidx 5) 0 .x5 (fun v => v) arg rfl (ptr:=base) rfl
    (YamuxEmit.RISCV64.reg23 _ _ ((prepare_read (by decide)).trans ptr))
    IdxFind.RISCV64.put5 rfl (by decide) (by decide) ?_ rfl
  change (⟨_,_,(t.regs.get? .x23).map fun v => (v + 0,8)⟩ : Observation) = _
  rw [ptr]
  rfl

theorem ld61 (e : Boundary c p s) (l : Live c p s t 61) (f : File) {base x : Word}
    (ptr : t.regs.get? .x23 = some base) (arg : Operand c p t (base + 8) x) :
    ∃ u, Segment c.base c.caller t f [event c.base 61 (some (base + 8,8))] u f ∧
      Live c p s u 62 ∧ Changed t u .x6 ∧ u.regs.get? .x6 = some x := by
  refine l.wordLoad e f (.Regidx 23) (.Regidx 6) 8 .x6 (fun v => v) arg rfl (ptr:=base) rfl
    (YamuxEmit.RISCV64.reg23 _ _ ((prepare_read (by decide)).trans ptr))
    IdxFind.RISCV64.put6 rfl (by decide) (by decide) ?_ rfl
  change (⟨_,_,(t.regs.get? .x23).map fun v => (v + 8,8)⟩ : Observation) = _
  rw [ptr]
  rfl

theorem ld63 (e : Boundary c p s) (l : Live c p s t 63) (f : File) {base x : Word}
    (ptr : t.regs.get? .x22 = some base) (arg : Operand c p t (base + 16) x) :
    ∃ u, Segment c.base c.caller t f [event c.base 63 (some (base + 16,8))] u f ∧
      Live c p s u 64 ∧ Changed t u .x7 ∧ u.regs.get? .x7 = some x := by
  refine l.wordLoad e f (.Regidx 22) (.Regidx 7) 16 .x7 (fun v => v) arg rfl (ptr:=base) rfl
    (YamuxEmit.RISCV64.reg22 _ _ ((prepare_read (by decide)).trans ptr))
    IdxFind.RISCV64.put7 rfl (by decide) (by decide) ?_ rfl
  change (⟨_,_,(t.regs.get? .x22).map fun v => (v + 16,8)⟩ : Observation) = _
  rw [ptr]
  rfl

theorem ld80 (e : Boundary c p s) (l : Live c p s t 80) (f : File) {base x : Word}
    (ptr : t.regs.get? .x22 = some base) (arg : Operand c p t (base + 88) x) :
    ∃ u, Segment c.base c.caller t f [event c.base 80 (some (base + 88,8))] u f ∧
      Live c p s u 81 ∧ Changed t u .x7 ∧ u.regs.get? .x7 = some x := by
  refine l.wordLoad e f (.Regidx 22) (.Regidx 7) 88 .x7 (fun v => v) arg rfl (ptr:=base) rfl
    (YamuxEmit.RISCV64.reg22 _ _ ((prepare_read (by decide)).trans ptr))
    IdxFind.RISCV64.put7 rfl (by decide) (by decide) ?_ rfl
  change (⟨_,_,(t.regs.get? .x22).map fun v => (v + 88,8)⟩ : Observation) = _
  rw [ptr]
  rfl

theorem ld132 (e : Boundary c p s) (l : Live c p s t 132) (f : File) {base x : Word}
    (ptr : t.regs.get? .x25 = some base) (arg : Operand c p t (base + 1008) x) :
    ∃ u, Segment c.base c.caller t f [event c.base 132 (some (base + 1008,8))] u f ∧
      Live c p s u 133 ∧ Changed t u .x5 ∧ u.regs.get? .x5 = some x := by
  refine l.wordLoad e f (.Regidx 25) (.Regidx 5) 1008 .x5 (fun v => v) arg rfl (ptr:=base) rfl
    (YamuxEmit.RISCV64.reg25 _ _ ((prepare_read (by decide)).trans ptr))
    IdxFind.RISCV64.put5 rfl (by decide) (by decide) ?_ rfl
  change (⟨_,_,(t.regs.get? .x25).map fun v => (v + 1008,8)⟩ : Observation) = _
  rw [ptr]
  rfl

theorem ge81 (e : Boundary c p s) (l : Live c p s t 81) (f : File) {x y : Word}
    (lhs : t.regs.get? .x7 = some x) (rhs : t.regs.get? .x6 = some y) :
    Step c p s t f 81 (if x < y then 82 else 91) none f := by
  have step := branchSegment (j:=91) (k:=82) e l f 40 (.Regidx 7) (.Regidx 6) .BGEU
    x y rfl rfl rfl (IdxFind.RISCV64.reg7 _ _ ((prepare_read (by decide)).trans lhs))
    (IdxFind.RISCV64.reg6 _ _ ((prepare_read (by decide)).trans rhs)) rfl
  rw [ScoreMeshLeave.RISCV64.rangeTest] at step
  by_cases cmp : x < y <;> simp only [cmp,decide_true,decide_false,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,if_true,if_false] at step ⊢ <;> exact step

theorem ge133 (e : Boundary c p s) (l : Live c p s t 133) (f : File) {x y : Word}
    (lhs : t.regs.get? .x5 = some x) (rhs : t.regs.get? .x10 = some y) :
    Step c p s t f 133 (if x < y then 134 else 140) none f := by
  have step := branchSegment (j:=140) (k:=134) e l f 28 (.Regidx 5) (.Regidx 10) .BGEU
    x y rfl rfl rfl (IdxFind.RISCV64.reg5 _ _ ((prepare_read (by decide)).trans lhs))
    (IdxFind.RISCV64.reg10 _ _ ((prepare_read (by decide)).trans rhs)) rfl
  rw [ScoreMeshLeave.RISCV64.rangeTest] at step
  by_cases cmp : x < y <;> simp only [cmp,decide_true,decide_false,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,if_true,if_false] at step ⊢ <;> exact step

end Libp2p.PeerScore.RISCV64
