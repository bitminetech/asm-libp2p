import Proofs.ShellRoomRISCV64Steps
import Proofs.IdxAddRISCV64Path

namespace Libp2p.IdxAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)

theorem pc_written (base : Address) (i : Fin 27) (t : Machine) (r : Register)
    (v : RegisterType r) :
    (writeAdvanced base i t r v).regs.get? .PC = some (sequentialTarget base i) :=
  read_put _ _ _

theorem pc_jumped (base : Address) (i : Fin 27) (t : Machine) (target : Address) :
    (jumpAdvanced base i t target).regs.get? .PC = some target :=
  read_put _ _ _

theorem pc_fallen (base : Address) (i : Fin 27) (t : Machine) :
    (fallthrough base i t).regs.get? .PC = some (sequentialTarget base i) :=
  read_put _ _ _

theorem reg_jumped (base : Address) (i : Fin 27) (t : Machine) (target : Address) (r : Register)
    (notPC : r ≠ .PC) (notNext : r ≠ .nextPC) :
    (jumpAdvanced base i t target).regs.get? r = t.regs.get? r := by
  rw [jumpAdvanced, read_put_other _ _ _ _ notPC, read_put_other _ _ _ _ notNext,
    prepared, read_put_other _ _ _ _ notNext]

theorem reg_fallen (base : Address) (i : Fin 27) (t : Machine) (r : Register)
    (notPC : r ≠ .PC) (notNext : r ≠ .nextPC) :
    (fallthrough base i t).regs.get? r = t.regs.get? r := by
  rw [fallthrough, read_put_other _ _ _ _ notPC, prepared, read_put_other _ _ _ _ notNext]

theorem evenOffset (base : Address) (offset : Nat) (even : base.toNat % 2 = 0)
    (aligned : offset % 2 = 0) :
    Sail.BitVec.access (base + BitVec.ofNat 64 offset) 0 = 0#1 :=
  Libp2p.VarintLength.RISCV64.aligned_offset base even offset aligned

theorem prepared_read_other (base : Address) (i : Fin 27) (t : Machine) (r : Register)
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

theorem reg16 (t : Machine) (value : Address) (known : t.regs.get? .x16 = some value) :
    (rX_bits (.Regidx 16)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x16 value known]

theorem put16 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 16) value).run t = .ok () (put t .x16 value) := rfl

open Sail.ConcurrencyInterfaceV1.PreSail
private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

theorem execute_srli (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value >>> (63 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 63 src dst .SRLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_right value
      (Sail.BitVec.extractLsb (63 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value >>> (63 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl

theorem execute_slli (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value <<< (2 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 2 src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_left value
      (Sail.BitVec.extractLsb (2 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value <<< (2 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl

structure Live (p : Placement) (s : Machine) (base : Address) (t : Machine) (i : Fin 27) : Prop where
  stable : Stable p s t
  same : t.mem = s.mem
  pc : t.regs.get? .PC = some (sitePC base i)

theorem Live.image {p : Placement} {s t : Machine} {base : Address} {i : Fin 27}
    (h : Live p s base t i) (image : ImageMapped (p.view s) base) : ImageMapped (p.view t) base :=
  Stable.codeImage h.same image

theorem Live.written {p : Placement} {s t : Machine} {base : Address} {i j : Fin 27}
    (h : Live p s base t i) (r : Register) (v : RegisterType r) (changed : volatile r = true)
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    Live p s base (writeAdvanced base i t r v) j := by
  refine ⟨stable_written _ changed h.stable, h.same, ?_⟩
  rw [pc_written, sequentialTarget, sitePC, sitePC, BitVec.add_assoc,
    ← BitVec.ofNat_add, next]

theorem prep_read {base : Address} {i : Fin 27} {t u : Machine} {r : Register} {v : RegisterType r}
    (h : t.regs.get? r = some v) (regs : u.regs = (prepared base i t).regs)
    (ne : r ≠ .nextPC) : u.regs.get? r = some v := by
  rw [regs, prepared, read_put_other _ _ _ _ ne, h]

end Libp2p.IdxAdd.RISCV64
