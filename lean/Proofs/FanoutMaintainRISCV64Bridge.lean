import Proofs.FanoutMaintainRISCV64View
import Models.FanoutMaintainRISCV64Permute
noncomputable section

namespace Libp2p.FanoutMaintain.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


open Crypto.RISCV64 (CPU savedRegisters)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree RAMAgrees)

variable {v w : CPU}

theorem ramCell (h : StateAgrees t v) (ok : v.mem.canRead x 1 = true) :
    t.mem.get? x.toNat = some (v.mem.read8 x) := by
  apply h.ram
  have rd := (Bool.and_eq_true_iff.mp ok).1
  simp only [Arm64.Memory.allPerm,Bool.and_true] at rd
  cases eq : v.mem.perm x with
  | some => rfl
  | none => rw [eq] at rd; contradiction

theorem viewCell (e : Boundary c p s) (h : StateAgrees t v) (ok : v.mem.canRead x 1 = true) :
    (view p t).read8 x = v.mem.read8 x := by
  change (t.mem.get? (p.physical x).toNat).getD 0 = _
  rw [e.flat,ramCell h ok]
  rfl

theorem gpr1 (g : StateAgrees u w) : u.regs.get? .x1 = some (w.reg 1) := by
  have eq : (u.regs.get? .x1).map id = some (w.reg 1) := g.regs.gprs 1
  simpa using eq

theorem gpr2 (g : StateAgrees u w) : u.regs.get? .x2 = some (w.reg 2) := by
  have eq : (u.regs.get? .x2).map id = some (w.reg 2) := g.regs.gprs 2
  simpa using eq

theorem gpr3 (g : StateAgrees u w) : u.regs.get? .x3 = some (w.reg 3) := by
  have eq : (u.regs.get? .x3).map id = some (w.reg 3) := g.regs.gprs 3
  simpa using eq

theorem gpr4 (g : StateAgrees u w) : u.regs.get? .x4 = some (w.reg 4) := by
  have eq : (u.regs.get? .x4).map id = some (w.reg 4) := g.regs.gprs 4
  simpa using eq

theorem gpr5 (g : StateAgrees u w) : u.regs.get? .x5 = some (w.reg 5) := by
  have eq : (u.regs.get? .x5).map id = some (w.reg 5) := g.regs.gprs 5
  simpa using eq

theorem gpr6 (g : StateAgrees u w) : u.regs.get? .x6 = some (w.reg 6) := by
  have eq : (u.regs.get? .x6).map id = some (w.reg 6) := g.regs.gprs 6
  simpa using eq

theorem gpr7 (g : StateAgrees u w) : u.regs.get? .x7 = some (w.reg 7) := by
  have eq : (u.regs.get? .x7).map id = some (w.reg 7) := g.regs.gprs 7
  simpa using eq

theorem gpr8 (g : StateAgrees u w) : u.regs.get? .x8 = some (w.reg 8) := by
  have eq : (u.regs.get? .x8).map id = some (w.reg 8) := g.regs.gprs 8
  simpa using eq

theorem gpr9 (g : StateAgrees u w) : u.regs.get? .x9 = some (w.reg 9) := by
  have eq : (u.regs.get? .x9).map id = some (w.reg 9) := g.regs.gprs 9
  simpa using eq

theorem gpr10 (g : StateAgrees u w) : u.regs.get? .x10 = some (w.reg 10) := by
  have eq : (u.regs.get? .x10).map id = some (w.reg 10) := g.regs.gprs 10
  simpa using eq

theorem gpr11 (g : StateAgrees u w) : u.regs.get? .x11 = some (w.reg 11) := by
  have eq : (u.regs.get? .x11).map id = some (w.reg 11) := g.regs.gprs 11
  simpa using eq

theorem gpr12 (g : StateAgrees u w) : u.regs.get? .x12 = some (w.reg 12) := by
  have eq : (u.regs.get? .x12).map id = some (w.reg 12) := g.regs.gprs 12
  simpa using eq

theorem gpr13 (g : StateAgrees u w) : u.regs.get? .x13 = some (w.reg 13) := by
  have eq : (u.regs.get? .x13).map id = some (w.reg 13) := g.regs.gprs 13
  simpa using eq

theorem gpr14 (g : StateAgrees u w) : u.regs.get? .x14 = some (w.reg 14) := by
  have eq : (u.regs.get? .x14).map id = some (w.reg 14) := g.regs.gprs 14
  simpa using eq

theorem gpr15 (g : StateAgrees u w) : u.regs.get? .x15 = some (w.reg 15) := by
  have eq : (u.regs.get? .x15).map id = some (w.reg 15) := g.regs.gprs 15
  simpa using eq

theorem gpr16 (g : StateAgrees u w) : u.regs.get? .x16 = some (w.reg 16) := by
  have eq : (u.regs.get? .x16).map id = some (w.reg 16) := g.regs.gprs 16
  simpa using eq

theorem gpr17 (g : StateAgrees u w) : u.regs.get? .x17 = some (w.reg 17) := by
  have eq : (u.regs.get? .x17).map id = some (w.reg 17) := g.regs.gprs 17
  simpa using eq

theorem gpr18 (g : StateAgrees u w) : u.regs.get? .x18 = some (w.reg 18) := by
  have eq : (u.regs.get? .x18).map id = some (w.reg 18) := g.regs.gprs 18
  simpa using eq

theorem gpr19 (g : StateAgrees u w) : u.regs.get? .x19 = some (w.reg 19) := by
  have eq : (u.regs.get? .x19).map id = some (w.reg 19) := g.regs.gprs 19
  simpa using eq

theorem gpr20 (g : StateAgrees u w) : u.regs.get? .x20 = some (w.reg 20) := by
  have eq : (u.regs.get? .x20).map id = some (w.reg 20) := g.regs.gprs 20
  simpa using eq

theorem gpr21 (g : StateAgrees u w) : u.regs.get? .x21 = some (w.reg 21) := by
  have eq : (u.regs.get? .x21).map id = some (w.reg 21) := g.regs.gprs 21
  simpa using eq

theorem gpr22 (g : StateAgrees u w) : u.regs.get? .x22 = some (w.reg 22) := by
  have eq : (u.regs.get? .x22).map id = some (w.reg 22) := g.regs.gprs 22
  simpa using eq

theorem gpr23 (g : StateAgrees u w) : u.regs.get? .x23 = some (w.reg 23) := by
  have eq : (u.regs.get? .x23).map id = some (w.reg 23) := g.regs.gprs 23
  simpa using eq

theorem gpr24 (g : StateAgrees u w) : u.regs.get? .x24 = some (w.reg 24) := by
  have eq : (u.regs.get? .x24).map id = some (w.reg 24) := g.regs.gprs 24
  simpa using eq

theorem gpr25 (g : StateAgrees u w) : u.regs.get? .x25 = some (w.reg 25) := by
  have eq : (u.regs.get? .x25).map id = some (w.reg 25) := g.regs.gprs 25
  simpa using eq

theorem gpr26 (g : StateAgrees u w) : u.regs.get? .x26 = some (w.reg 26) := by
  have eq : (u.regs.get? .x26).map id = some (w.reg 26) := g.regs.gprs 26
  simpa using eq

theorem gpr27 (g : StateAgrees u w) : u.regs.get? .x27 = some (w.reg 27) := by
  have eq : (u.regs.get? .x27).map id = some (w.reg 27) := g.regs.gprs 27
  simpa using eq

theorem gpr28 (g : StateAgrees u w) : u.regs.get? .x28 = some (w.reg 28) := by
  have eq : (u.regs.get? .x28).map id = some (w.reg 28) := g.regs.gprs 28
  simpa using eq

theorem gpr29 (g : StateAgrees u w) : u.regs.get? .x29 = some (w.reg 29) := by
  have eq : (u.regs.get? .x29).map id = some (w.reg 29) := g.regs.gprs 29
  simpa using eq

theorem gpr30 (g : StateAgrees u w) : u.regs.get? .x30 = some (w.reg 30) := by
  have eq : (u.regs.get? .x30).map id = some (w.reg 30) := g.regs.gprs 30
  simpa using eq

theorem gpr31 (g : StateAgrees u w) : u.regs.get? .x31 = some (w.reg 31) := by
  have eq : (u.regs.get? .x31).map id = some (w.reg 31) := g.regs.gprs 31
  simpa using eq


theorem preservedRegs (h : StateAgrees t v) (g : StateAgrees u w)
    (system : SystemRegistersAgree t u) (save : RandomBelow.RISCV64.preserved v w) :
    ∀ r, volatile r = false → u.regs.get? r = t.regs.get? r := by
  intro r ok
  cases r <;> first | contradiction | (apply system; decide) | skip
  case x3 =>
    have eq : w.reg 3 = v.reg 3 := save.2 3 (by decide)
    exact (gpr3 g).trans ((congrArg some eq).trans (gpr3 h).symm)
  case x4 =>
    have eq : w.reg 4 = v.reg 4 := save.2 4 (by decide)
    exact (gpr4 g).trans ((congrArg some eq).trans (gpr4 h).symm)
  case x8 =>
    have eq : w.reg 8 = v.reg 8 := congrArg (fun a : Vector (BitVec 64) 8 => a[0]) save.1
    exact (gpr8 g).trans ((congrArg some eq).trans (gpr8 h).symm)
  case x9 =>
    have eq : w.reg 9 = v.reg 9 := congrArg (fun a : Vector (BitVec 64) 8 => a[1]) save.1
    exact (gpr9 g).trans ((congrArg some eq).trans (gpr9 h).symm)
  case x18 =>
    have eq : w.reg 18 = v.reg 18 := congrArg (fun a : Vector (BitVec 64) 8 => a[2]) save.1
    exact (gpr18 g).trans ((congrArg some eq).trans (gpr18 h).symm)
  case x19 =>
    have eq : w.reg 19 = v.reg 19 := congrArg (fun a : Vector (BitVec 64) 8 => a[3]) save.1
    exact (gpr19 g).trans ((congrArg some eq).trans (gpr19 h).symm)
  case x20 =>
    have eq : w.reg 20 = v.reg 20 := congrArg (fun a : Vector (BitVec 64) 8 => a[4]) save.1
    exact (gpr20 g).trans ((congrArg some eq).trans (gpr20 h).symm)
  case x21 =>
    have eq : w.reg 21 = v.reg 21 := congrArg (fun a : Vector (BitVec 64) 8 => a[5]) save.1
    exact (gpr21 g).trans ((congrArg some eq).trans (gpr21 h).symm)
  case x22 =>
    have eq : w.reg 22 = v.reg 22 := congrArg (fun a : Vector (BitVec 64) 8 => a[6]) save.1
    exact (gpr22 g).trans ((congrArg some eq).trans (gpr22 h).symm)
  case x23 =>
    have eq : w.reg 23 = v.reg 23 := congrArg (fun a : Vector (BitVec 64) 8 => a[7]) save.1
    exact (gpr23 g).trans ((congrArg some eq).trans (gpr23 h).symm)
  case x24 =>
    have eq : w.reg 24 = v.reg 24 := save.2 24 (by decide)
    exact (gpr24 g).trans ((congrArg some eq).trans (gpr24 h).symm)
  case x25 =>
    have eq : w.reg 25 = v.reg 25 := save.2 25 (by decide)
    exact (gpr25 g).trans ((congrArg some eq).trans (gpr25 h).symm)
  case x26 =>
    have eq : w.reg 26 = v.reg 26 := save.2 26 (by decide)
    exact (gpr26 g).trans ((congrArg some eq).trans (gpr26 h).symm)
  case x27 =>
    have eq : w.reg 27 = v.reg 27 := save.2 27 (by decide)
    exact (gpr27 g).trans ((congrArg some eq).trans (gpr27 h).symm)

theorem regsPresent (g : StateAgrees u w) (system : SystemRegistersAgree t u) :
    ∀ r, r ≠ .PC → r ≠ .nextPC → (t.regs.get? r).isSome → (u.regs.get? r).isSome := by
  intro r rpc rn init
  cases r <;> first | contradiction | (apply (congrArg Option.isSome (system _ ?_)).trans init; decide) | skip
  case x1 =>
    have eq : u.regs.get? .x1 = some (w.reg 1) := gpr1 g
    rw [eq]; rfl
  case x2 =>
    have eq : u.regs.get? .x2 = some (w.reg 2) := gpr2 g
    rw [eq]; rfl
  case x3 =>
    have eq : u.regs.get? .x3 = some (w.reg 3) := gpr3 g
    rw [eq]; rfl
  case x4 =>
    have eq : u.regs.get? .x4 = some (w.reg 4) := gpr4 g
    rw [eq]; rfl
  case x5 =>
    have eq : u.regs.get? .x5 = some (w.reg 5) := gpr5 g
    rw [eq]; rfl
  case x6 =>
    have eq : u.regs.get? .x6 = some (w.reg 6) := gpr6 g
    rw [eq]; rfl
  case x7 =>
    have eq : u.regs.get? .x7 = some (w.reg 7) := gpr7 g
    rw [eq]; rfl
  case x8 =>
    have eq : u.regs.get? .x8 = some (w.reg 8) := gpr8 g
    rw [eq]; rfl
  case x9 =>
    have eq : u.regs.get? .x9 = some (w.reg 9) := gpr9 g
    rw [eq]; rfl
  case x10 =>
    have eq : u.regs.get? .x10 = some (w.reg 10) := gpr10 g
    rw [eq]; rfl
  case x11 =>
    have eq : u.regs.get? .x11 = some (w.reg 11) := gpr11 g
    rw [eq]; rfl
  case x12 =>
    have eq : u.regs.get? .x12 = some (w.reg 12) := gpr12 g
    rw [eq]; rfl
  case x13 =>
    have eq : u.regs.get? .x13 = some (w.reg 13) := gpr13 g
    rw [eq]; rfl
  case x14 =>
    have eq : u.regs.get? .x14 = some (w.reg 14) := gpr14 g
    rw [eq]; rfl
  case x15 =>
    have eq : u.regs.get? .x15 = some (w.reg 15) := gpr15 g
    rw [eq]; rfl
  case x16 =>
    have eq : u.regs.get? .x16 = some (w.reg 16) := gpr16 g
    rw [eq]; rfl
  case x17 =>
    have eq : u.regs.get? .x17 = some (w.reg 17) := gpr17 g
    rw [eq]; rfl
  case x18 =>
    have eq : u.regs.get? .x18 = some (w.reg 18) := gpr18 g
    rw [eq]; rfl
  case x19 =>
    have eq : u.regs.get? .x19 = some (w.reg 19) := gpr19 g
    rw [eq]; rfl
  case x20 =>
    have eq : u.regs.get? .x20 = some (w.reg 20) := gpr20 g
    rw [eq]; rfl
  case x21 =>
    have eq : u.regs.get? .x21 = some (w.reg 21) := gpr21 g
    rw [eq]; rfl
  case x22 =>
    have eq : u.regs.get? .x22 = some (w.reg 22) := gpr22 g
    rw [eq]; rfl
  case x23 =>
    have eq : u.regs.get? .x23 = some (w.reg 23) := gpr23 g
    rw [eq]; rfl
  case x24 =>
    have eq : u.regs.get? .x24 = some (w.reg 24) := gpr24 g
    rw [eq]; rfl
  case x25 =>
    have eq : u.regs.get? .x25 = some (w.reg 25) := gpr25 g
    rw [eq]; rfl
  case x26 =>
    have eq : u.regs.get? .x26 = some (w.reg 26) := gpr26 g
    rw [eq]; rfl
  case x27 =>
    have eq : u.regs.get? .x27 = some (w.reg 27) := gpr27 g
    rw [eq]; rfl
  case x28 =>
    have eq : u.regs.get? .x28 = some (w.reg 28) := gpr28 g
    rw [eq]; rfl
  case x29 =>
    have eq : u.regs.get? .x29 = some (w.reg 29) := gpr29 g
    rw [eq]; rfl
  case x30 =>
    have eq : u.regs.get? .x30 = some (w.reg 30) := gpr30 g
    rw [eq]; rfl
  case x31 =>
    have eq : u.regs.get? .x31 = some (w.reg 31) := gpr31 g
    rw [eq]; rfl

theorem Stable.draw (h : Stable p s t) (before : StateAgrees t v)
    (after : StateAgrees u w) (system : SystemRegistersAgree t u)
    (save : RandomBelow.RISCV64.preserved v w)
    (rd : ∀ x, p.ordinary x → w.mem.canRead x 1 = true) : Stable p s u := by
  refine ⟨fun r ok => (preservedRegs before after system save r ok).trans (h.registers r ok),
    fun r pc next init => regsPresent after system r pc next (h.initialized _ pc next init),?_⟩
  intro a ha
  rw [ramCell after (rd _ ha)]
  rfl

end Libp2p.FanoutMaintain.RISCV64
