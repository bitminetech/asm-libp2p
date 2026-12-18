import Proofs.ShellRoomRISCV64Steps
import Proofs.ShellAcceptPendingRISCV64Path

namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)

theorem pc_written (base : Address) (i : Fin 74) (t : Machine) (r : Register)
    (v : RegisterType r) :
    (writeAdvanced base i t r v).regs.get? .PC = some (sequentialTarget base i) :=
  read_put _ _ _

theorem pc_jumped (base : Address) (i : Fin 74) (t : Machine) (target : Address) :
    (jumpAdvanced base i t target).regs.get? .PC = some target :=
  read_put _ _ _

theorem pc_fallen (base : Address) (i : Fin 74) (t : Machine) :
    (fallthrough base i t).regs.get? .PC = some (sequentialTarget base i) :=
  read_put _ _ _

theorem reg_jumped (base : Address) (i : Fin 74) (t : Machine) (target : Address) (r : Register)
    (notPC : r ≠ .PC) (notNext : r ≠ .nextPC) :
    (jumpAdvanced base i t target).regs.get? r = t.regs.get? r := by
  rw [jumpAdvanced, read_put_other _ _ _ _ notPC, read_put_other _ _ _ _ notNext,
    prepared, read_put_other _ _ _ _ notNext]

theorem reg_fallen (base : Address) (i : Fin 74) (t : Machine) (r : Register)
    (notPC : r ≠ .PC) (notNext : r ≠ .nextPC) :
    (fallthrough base i t).regs.get? r = t.regs.get? r := by
  rw [fallthrough, read_put_other _ _ _ _ notPC, prepared, read_put_other _ _ _ _ notNext]

theorem evenOffset (base : Address) (offset : Nat) (even : base.toNat % 2 = 0)
    (aligned : offset % 2 = 0) :
    Sail.BitVec.access (base + BitVec.ofNat 64 offset) 0 = 0#1 :=
  Libp2p.VarintLength.RISCV64.aligned_offset base even offset aligned

theorem prepared_read_other (base : Address) (i : Fin 74) (t : Machine) (r : Register)
    (notNext : r ≠ .nextPC) : (prepared base i t).regs.get? r = t.regs.get? r :=
  read_put_other _ _ _ _ notNext

theorem reg10 (t : Machine) (value : Address) (known : t.regs.get? .x10 = some value) :
    (rX_bits (.Regidx 10)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x10 value known]

theorem put10 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 10) value).run t = .ok () (put t .x10 value) := rfl

theorem reg11 (t : Machine) (value : Address) (known : t.regs.get? .x11 = some value) :
    (rX_bits (.Regidx 11)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x11 value known]

theorem put11 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 11) value).run t = .ok () (put t .x11 value) := rfl

theorem reg12 (t : Machine) (value : Address) (known : t.regs.get? .x12 = some value) :
    (rX_bits (.Regidx 12)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x12 value known]

theorem put12 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 12) value).run t = .ok () (put t .x12 value) := rfl

theorem reg13 (t : Machine) (value : Address) (known : t.regs.get? .x13 = some value) :
    (rX_bits (.Regidx 13)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x13 value known]

theorem put13 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 13) value).run t = .ok () (put t .x13 value) := rfl

theorem reg14 (t : Machine) (value : Address) (known : t.regs.get? .x14 = some value) :
    (rX_bits (.Regidx 14)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x14 value known]

theorem put14 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 14) value).run t = .ok () (put t .x14 value) := rfl

theorem reg15 (t : Machine) (value : Address) (known : t.regs.get? .x15 = some value) :
    (rX_bits (.Regidx 15)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x15 value known]

theorem put15 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 15) value).run t = .ok () (put t .x15 value) := rfl

theorem reg1 (t : Machine) (value : Address) (known : t.regs.get? .x1 = some value) :
    (rX_bits (.Regidx 1)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x1 value known]

theorem put1 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 1) value).run t = .ok () (put t .x1 value) := rfl

theorem reg2 (t : Machine) (value : Address) (known : t.regs.get? .x2 = some value) :
    (rX_bits (.Regidx 2)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x2 value known]

theorem put2 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 2) value).run t = .ok () (put t .x2 value) := rfl

theorem reg5 (t : Machine) (value : Address) (known : t.regs.get? .x5 = some value) :
    (rX_bits (.Regidx 5)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x5 value known]

theorem put5 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 5) value).run t = .ok () (put t .x5 value) := rfl

theorem reg6 (t : Machine) (value : Address) (known : t.regs.get? .x6 = some value) :
    (rX_bits (.Regidx 6)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x6 value known]

theorem put6 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 6) value).run t = .ok () (put t .x6 value) := rfl

theorem reg7 (t : Machine) (value : Address) (known : t.regs.get? .x7 = some value) :
    (rX_bits (.Regidx 7)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x7 value known]

theorem put7 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 7) value).run t = .ok () (put t .x7 value) := rfl

theorem reg9 (t : Machine) (value : Address) (known : t.regs.get? .x9 = some value) :
    (rX_bits (.Regidx 9)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x9 value known]

theorem put9 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 9) value).run t = .ok () (put t .x9 value) := rfl

theorem reg18 (t : Machine) (value : Address) (known : t.regs.get? .x18 = some value) :
    (rX_bits (.Regidx 18)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x18 value known]

theorem put18 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 18) value).run t = .ok () (put t .x18 value) := rfl

theorem reg19 (t : Machine) (value : Address) (known : t.regs.get? .x19 = some value) :
    (rX_bits (.Regidx 19)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x19 value known]

theorem put19 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 19) value).run t = .ok () (put t .x19 value) := rfl

theorem reg20 (t : Machine) (value : Address) (known : t.regs.get? .x20 = some value) :
    (rX_bits (.Regidx 20)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x20 value known]

theorem put20 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 20) value).run t = .ok () (put t .x20 value) := rfl

theorem reg21 (t : Machine) (value : Address) (known : t.regs.get? .x21 = some value) :
    (rX_bits (.Regidx 21)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x21 value known]

theorem put21 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 21) value).run t = .ok () (put t .x21 value) := rfl

theorem reg22 (t : Machine) (value : Address) (known : t.regs.get? .x22 = some value) :
    (rX_bits (.Regidx 22)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x22 value known]

theorem put22 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 22) value).run t = .ok () (put t .x22 value) := rfl

theorem reg28 (t : Machine) (value : Address) (known : t.regs.get? .x28 = some value) :
    (rX_bits (.Regidx 28)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x28 value known]

theorem put28 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 28) value).run t = .ok () (put t .x28 value) := rfl

theorem reg17 (t : Machine) (value : Address) (known : t.regs.get? .x17 = some value) :
    (rX_bits (.Regidx 17)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x17 value known]

theorem put17 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 17) value).run t = .ok () (put t .x17 value) := rfl

theorem reg16 (t : Machine) (value : Address) (known : t.regs.get? .x16 = some value) :
    (rX_bits (.Regidx 16)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x16 value known]

theorem put16 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 16) value).run t = .ok () (put t .x16 value) := rfl

structure Live (p : Placement) (s : Machine) (base : Address) (t : Machine) (i : Fin 74) : Prop where
  stable : Stable p s t
  image : ImageMapped (p.view t) base
  pc : t.regs.get? .PC = some (sitePC base i)

theorem Live.written {p : Placement} {s t : Machine} {base : Address} {i j : Fin 74}
    (h : Live p s base t i) (r : Register) (v : RegisterType r) (changed : volatile r = true)
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    Live p s base (writeAdvanced base i t r v) j := by
  refine ⟨stable_written _ changed h.stable, h.image, ?_⟩
  rw [pc_written, sequentialTarget, sitePC, sitePC, BitVec.add_assoc,
    ← BitVec.ofNat_add, next]

theorem prep_read {base : Address} {i : Fin 74} {t u : Machine} {r : Register} {v : RegisterType r}
    (h : t.regs.get? r = some v) (regs : u.regs = (prepared base i t).regs)
    (ne : r ≠ .nextPC) : u.regs.get? r = some v := by
  rw [regs, prepared, read_put_other _ _ _ _ ne, h]

end Libp2p.ShellAcceptPending.RISCV64
