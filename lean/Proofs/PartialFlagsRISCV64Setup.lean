import Proofs.PartialFlagsRISCV64Return
import Proofs.ShellSizeRISCV64Steps

namespace Libp2p.PartialFlags.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem reg10 (s : Machine) (v : Address) (h : s.regs.get? .x10 = some v) :
    (rX_bits (.Regidx 10)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, TopicTidy.RISCV64.run_read s .x10 v h]

theorem reg11 (s : Machine) (v : Address) (h : s.regs.get? .x11 = some v) :
    (rX_bits (.Regidx 11)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, TopicTidy.RISCV64.run_read s .x11 v h]

theorem reg5 (s : Machine) (v : Address) (h : s.regs.get? .x5 = some v) :
    (rX_bits (.Regidx 5)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, TopicTidy.RISCV64.run_read s .x5 v h]

theorem reg6 (s : Machine) (v : Address) (h : s.regs.get? .x6 = some v) :
    (rX_bits (.Regidx 6)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, TopicTidy.RISCV64.run_read s .x6 v h]

theorem reg7 (s : Machine) (v : Address) (h : s.regs.get? .x7 = some v) :
    (rX_bits (.Regidx 7)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, TopicTidy.RISCV64.run_read s .x7 v h]

theorem put10 (s : Machine) (v : Address) :
    (wX_bits (.Regidx 10) v).run s = .ok () (put s .x10 v) := rfl

theorem put11 (s : Machine) (v : Address) :
    (wX_bits (.Regidx 11) v).run s = .ok () (put s .x11 v) := rfl

theorem put5 (s : Machine) (v : Address) :
    (wX_bits (.Regidx 5) v).run s = .ok () (put s .x5 v) := rfl

theorem put6 (s : Machine) (v : Address) :
    (wX_bits (.Regidx 6) v).run s = .ok () (put s .x6 v) := rfl

theorem put7 (s : Machine) (v : Address) :
    (wX_bits (.Regidx 7) v).run s = .ok () (put s .x7 v) := rfl

theorem prepared_register (base : Address) (i : Fin 27) (s : Machine)
    (r : Register) (unchanged : r ≠ .nextPC) :
    (prepared base i s).regs.get? r = s.regs.get? r :=
  read_put_other _ _ _ _ unchanged

theorem written_pc (base : Address) (i : Fin 27) (s : Machine)
    (r : Register) (v : RegisterType r) :
    (writeAdvanced base i s r v).regs.get? .PC = some (sequentialTarget base i) :=
  read_put _ _ _

theorem jump_pc (base : Address) (i : Fin 27) (s : Machine) (target : Address) :
    (jumpAdvanced base i s target).regs.get? .PC = some target := read_put _ _ _

theorem jump_register (base : Address) (i : Fin 27) (s : Machine) (target : Address)
    (r : Register) (notPC : r ≠ .PC) (notNextPC : r ≠ .nextPC) :
    (jumpAdvanced base i s target).regs.get? r = s.regs.get? r := by
  simp only [jumpAdvanced, prepared, read_put_other _ _ _ _ notPC,
    read_put_other _ _ _ _ notNextPC]

theorem fall_pc (base : Address) (i : Fin 27) (s : Machine) :
    (fallthrough base i s).regs.get? .PC = some (sequentialTarget base i) :=
  read_put _ _ _

theorem fall_register (base : Address) (i : Fin 27) (s : Machine)
    (r : Register) (notPC : r ≠ .PC) (notNextPC : r ≠ .nextPC) :
    (fallthrough base i s).regs.get? r = s.regs.get? r := by
  simp only [fallthrough, prepared, read_put_other _ _ _ _ notPC,
    read_put_other _ _ _ _ notNextPC]

private theorem aligned_sum (a b : Address) (ha : a.toNat % 8 = 0) (hb : b.toNat % 8 = 0) :
    (a + b).toNat % 8 = 0 := by
  rw [BitVec.toNat_add]
  have mod8 (n : Nat) : n % 2^64 % 8 = n % 8 := Nat.mod_mod_of_dvd _ (by decide)
  rw [mod8, Nat.add_mod, ha, hb]

private theorem aligned_offset8 (a : Address) (off : Nat) (ha : a.toNat % 8 = 0)
    (hoff : off % 8 = 0) : (offset a off).toNat % 8 = 0 := by
  apply aligned_sum _ _ ha
  rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  exact hoff

theorem loanAligned {p : Placement} {s : Machine} {base state query output stop addr : Address}
    {data : CallData} (b : Boundary p s base state query output stop data)
    (loan : Borrowed state query data addr 8) : addr.toNat % 8 = 0 := by
  have stateAligned : state.toNat % 8 = 0 := by rw [← b.stateMatches]; exact b.geometry.stateAligned
  cases loan with
  | config => exact aligned_offset8 _ _ stateAligned rfl
  | peer => exact b.queryAligned
  | peerTable => exact aligned_offset8 _ _ stateAligned rfl
  | capability h =>
    apply aligned_offset8 _ _ b.geometry.stateAligned
    have aligned := (b.geometry.activeTables h).peerAligned
    unfold peerRecordBytes peerFlagsOffset
    omega
  | topic => exact aligned_offset8 _ _ b.queryAligned rfl
  | topicCount => exact aligned_offset8 _ _ stateAligned rfl
  | subscriptionTable => exact aligned_offset8 _ _ stateAligned rfl
  | subscription h _ =>
    apply aligned_offset8 _ _ b.geometry.stateAligned
    have aligned := (b.geometry.activeTables h).subscriptionAligned
    unfold subscriptionRecordBytes
    omega

theorem snapshotAt {p : Placement} {s t : Machine} {base state query output stop : Address}
    {data : CallData} (b : Boundary p s base state query output stop data)
    (same : t.mem = s.mem) (a : Address) :
    mappedBytes (p.view t) a 8 = data.snapshot.read a := by
  rw [b.snapshot]
  simp only [Placement.view, same]

theorem shift_right (s : Machine) (src dst : regidx) (amount : BitVec 6) (x : BitVec 64)
    (read : (rX_bits src).run s = .ok x s) (after : Machine)
    (write : (wX_bits dst (x >>> amount.toNat)).run s = .ok () after) :
    (execute_SHIFTIOP amount src dst .SRLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, TopicTidy.RISCV64.run_bind, read, TopicTidy.RISCV64.run_pure, RETIRE_SUCCESS]
  have value : Sail.shift_bits_right x (Sail.BitVec.extractLsb amount ((Int.ofNat LeanRV64D.Functions.log2_xlen - 1).toNat) 0) =
      x >>> amount.toNat := by
    change x >>> (amount.extractLsb' 0 6).toNat = _
    rw [BitVec.extractLsb'_eq_self]
  erw [value, write]

theorem shift_left (s : Machine) (src dst : regidx) (amount : BitVec 6) (x : BitVec 64)
    (read : (rX_bits src).run s = .ok x s) (after : Machine)
    (write : (wX_bits dst (x <<< amount.toNat)).run s = .ok () after) :
    (execute_SHIFTIOP amount src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, TopicTidy.RISCV64.run_bind, read, TopicTidy.RISCV64.run_pure, RETIRE_SUCCESS]
  have value : Sail.shift_bits_left x (Sail.BitVec.extractLsb amount ((Int.ofNat LeanRV64D.Functions.log2_xlen - 1).toNat) 0) =
      x <<< amount.toNat := by
    change x <<< (amount.extractLsb' 0 6).toNat = _
    rw [BitVec.extractLsb'_eq_self]
  erw [value, write]

end Libp2p.PartialFlags.RISCV64
