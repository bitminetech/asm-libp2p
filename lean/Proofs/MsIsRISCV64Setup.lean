import Proofs.MsIsRISCV64Locality
import Proofs.ShellSizeRISCV64Steps
import Proofs.QCloseRISCV64Boundary

namespace Libp2p.MsIs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord patchWord_mem_congr)
open ShellSize.RISCV64 (execute_addi)

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

theorem next_pc (base : Address) (i j : Fin 24)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequential base i = sitePC base j := by
  unfold sequential sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

theorem updated {base : Address} {i : Fin 24} {s : Machine} {r : Register}
    (v : RegisterType r) (noPC : r ≠ .PC) :
    (advanceRegister base i s r v).regs.get? r = some v :=
  (read_put_other _ _ _ _ noPC).trans (read_put _ _ _)

theorem unchanged {base : Address} {i : Fin 24} {s : Machine} {r other : Register}
    (v : RegisterType r) (noPC : other ≠ .PC) (noNext : other ≠ .nextPC) (different : other ≠ r) :
    (advanceRegister base i s r v).regs.get? other = s.regs.get? other :=
  (read_put_other _ _ _ _ noPC).trans ((read_put_other _ _ _ _ different).trans (prepare_read noNext))

theorem stored_reg {p : Placement} {base : Address} {i : Fin 24} {s : Machine} {r : Register}
    (a v : Address) (noPC : r ≠ .PC) (noNext : r ≠ .nextPC) :
    (storeAdvanced p base i s a v).regs.get? r = s.regs.get? r :=
  (read_put_other _ _ _ _ noPC).trans (prepare_read noNext)

theorem stored_mem {p : Placement} {base : Address} {i : Fin 24} {s : Machine} (a v : Address) :
    (storeAdvanced p base i s a v).mem = (patchWord s (p.physical a) v).mem :=
  patchWord_mem_congr _ _ _ _ rfl

theorem read_prepared {base : Address} {i : Fin 24} {s m : Machine} {r : Register} {v : RegisterType r}
    (eq : m.regs = (prepare base i s).regs) (allowed : r ≠ .nextPC)
    (before : s.regs.get? r = some v) : m.regs.get? r = some v := by
  rw [eq, prepare_read allowed, before]

theorem read1 (m : Machine) (v : Address) (live : m.regs.get? .x1 = some v) :
    (rX_bits (.Regidx 1)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x1 _ live] <;>
    exact run_read m .x1 _ live

theorem read2 (m : Machine) (v : Address) (live : m.regs.get? .x2 = some v) :
    (rX_bits (.Regidx 2)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x2 _ live] <;>
    exact run_read m .x2 _ live

theorem read5 (m : Machine) (v : Address) (live : m.regs.get? .x5 = some v) :
    (rX_bits (.Regidx 5)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x5 _ live] <;>
    exact run_read m .x5 _ live

theorem read6 (m : Machine) (v : Address) (live : m.regs.get? .x6 = some v) :
    (rX_bits (.Regidx 6)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x6 _ live] <;>
    exact run_read m .x6 _ live

theorem read10 (m : Machine) (v : Address) (live : m.regs.get? .x10 = some v) :
    (rX_bits (.Regidx 10)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ live] <;>
    exact run_read m .x10 _ live

theorem read11 (m : Machine) (v : Address) (live : m.regs.get? .x11 = some v) :
    (rX_bits (.Regidx 11)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ live] <;>
    exact run_read m .x11 _ live

theorem stack_slot (c : Call) (i : Nat)
    (aligned : c.stack.toNat % 16 = 0) (lower : 80 ≤ c.stack.toNat) :
    (c.slot i).toNat % 8 = 0 := by
  apply QClose.RISCV64.aligned_offset
  · change (c.stack - 80#64).toNat % 8 = 0
    rw [BitVec.toNat_sub_of_le lower]
    change (c.stack.toNat - 80) % 8 = 0
    omega
  · omega

theorem stack_index (c : Call) (i : Nat) (lower : 2 ≤ i) :
    c.job + BitVec.ofNat 64 (8 * i - 16) = c.slot i := by
  unfold Call.job Call.slot Call.stackBase
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  congr 1
  have eq : 8 * i = 16 + (8 * i - 16) := by omega
  rw [show BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (16 + (8 * i - 16)) from
    congrArg (BitVec.ofNat 64) eq, BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

structure AtSite (c : Call) (p : Placement) (before s : Machine) (i : Fin 24) : Prop where
  stable : Stable p before s
  loaded : Loaded c p s
  pc : s.regs.get? .PC = some (sitePC c.base i)

theorem AtSite.register {c : Call} {p : Placement} {before s : Machine} {i j : Fin 24}
    (here : AtSite c p before s i) (r : Register) (v : RegisterType r)
    (allowed : volatile r = true)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    AtSite c p before (advanceRegister c.base i s r v) j :=
  ⟨advance_stable here.stable _ _ _ _ allowed, here.loaded.memory rfl,
    (read_put _ _ _).trans (congrArg some (next_pc _ _ _ adjacent))⟩

theorem AtSite.store {c : Call} {p : Placement} {before s : Machine} {i j : Fin 24}
    (entry : Entry c p before) (here : AtSite c p before s i) (a v : Address)
    (allowed : c.writable a)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    AtSite c p before (storeAdvanced p c.base i s a v) j :=
  ⟨(((here.stable.put .nextPC _ rfl).patch _ _ (entry.ordinary _ allowed)).put .PC _ rfl),
    (entry.patchLoaded here.loaded allowed v).memory (stored_mem a v),
    (read_put _ _ _).trans (congrArg some (next_pc _ _ _ adjacent))⟩

theorem slot_permitted (c : Call) (i : Fin 10) : c.writable (c.slot i.val) :=
  .inl ⟨i, rfl⟩

theorem slot_read (c : Call) (i : Fin 10) : c.readable (c.slot i.val) :=
  .inl ⟨i, rfl⟩

theorem entrySite {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) : AtSite c p s s 0 := by
  refine ⟨Stable.refl p s, ⟨e.wrapper, e.compare, e.equal⟩, ?_⟩
  change s.regs.get? .PC = some (c.base + 0#64)
  rw [BitVec.add_zero]
  exact e.pc

end Libp2p.MsIs.RISCV64
