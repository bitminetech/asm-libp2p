import Requirements.ShellSockaddrRISCV64
import Proofs.ShellPollSetRISCV64RAM
import Proofs.ShellRoomRISCV64Steps
import Proofs.ShellSizeRISCV64Steps

namespace Libp2p.ShellSockaddr.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2500000

theorem virtualWrite {s : Machine} {address physical : Address} {n : Nat}
    (ram : WriteAt s address physical n) (width : n = 2 ∨ n = 4 ∨ n = 8)
    (aligned : address.toNat % n = 0) (value : BitVec (8 * n))
    (status : Address) (mode : SATPMode) (saved : s.regs.get? .mstatus = some status)
    (noOverride : _get_Mstatus_MPRV status = 0#1) (user : s.regs.get? .cur_privilege = some .User)
    (selected : (translationMode .User).run s = .ok mode s) :
    (vmem_write_addr (.Virtaddr address) n value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWidth n s physical value) := by
  have ms := run_read s .mstatus status saved
  have pl := run_read s .cur_privilege .User user
  have priv : (effectivePrivilege (.Store .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, noOverride]
  have trans := ram.trans
  have permit := ram.permit
  have data := ram.data value
  have align : is_aligned_vaddr (.Virtaddr address) n = true := by
    rcases width with rfl | rfl | rfl
    · exact Libp2p.ShellPollEvents.RISCV64.read_half_aligned _ aligned
    · exact Libp2p.ShellPollSet.RISCV64.read_four_aligned _ aligned
    · exact Discv5.IPLAN.RISCV64.read_word_aligned _ aligned
  have page : (split_on_page_boundary address n).run s = .ok (n, 0) s := by
    rcases width with rfl | rfl | rfl
    · exact Libp2p.ShellPollEvents.RISCV64.read_half_single_page _ _ aligned
    · exact Libp2p.ShellPollSet.RISCV64.read_four_single_page _ _ aligned
    · exact Discv5.IPLAN.RISCV64.read_word_single_page _ _ aligned
  simp only [EStateM.run, BitVec.setWidth_eq] at ms pl priv selected trans permit page data
  rcases width with rfl | rfl | rfl
  all_goals
    have low : Sail.BitVec.extractLsb value _ 0 = value := BitVec.extractLsb'_eq_self
    simp [vmem_write_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
      ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
      bind, EStateM.bind, pure, EStateM.pure, align, Functions.not, bits_of_virtaddr, page, ms, pl, priv,
      selected, sys_misaligned_order_decreasing, trans, permit, data, low, PreSail.assert,
      is_store_conditional]

theorem storeVM {s : Machine} {address physical : Address} {n : Nat}
    (ram : WriteAt s address physical n) (src : regidx) (base imm : Address)
    (reads : (rX_bits src).run s = .ok base s) (effective : base + imm = address)
    (v : BitVec (8 * n))
    (write : (vmem_write_addr (.Virtaddr address) n v (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWidth n s physical v)) :
    (vmem_write src imm n v (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWidth n s physical v) := by
  have unmasked := ram.unmasked
  simp only [EStateM.run] at reads unmasked write
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, reads, effective, unmasked, write,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

theorem executeStore (s t : Machine) (offset : BitVec 12) (src dst : regidx) (n : Nat)
    (width : n = 2 ∨ n = 4 ∨ n = 8) (word : Address)
    (rd : (rX_bits src).run s = .ok word s)
    (wr : (vmem_write dst (sign_extend (m := 64) offset) n (word.setWidth (8 * n))
      (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE offset src dst n).run s = .ok (.Retire_Success ()) t := by
  have grant : ((PreSail.assert (n ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := by
    rcases width with rfl | rfl | rfl <;> rfl
  simp only [execute_STORE, run_bind, run_pure, grant, rd]
  rcases width with rfl | rfl | rfl
  all_goals
    erw [show (Sail.BitVec.extractLsb word _ 0).setWidth _ = word.setWidth _ by
      first | rfl | rw [BitVec.setWidth_eq]; exact BitVec.extractLsb'_eq_self, wr]
    rfl

theorem executeLoad (s t : Machine) (offset : BitVec 12) (src dst : regidx)
    (n : Nat) (width : n = 4 ∨ n = 8) (word : BitVec (8 * n))
    (rd : (vmem_read src (sign_extend (m := 64) offset) n (.Load .Data) false false false).run s = .ok (.Ok word) s)
    (wr : (wX_bits dst (extend_value (n == 4) word)).run s = .ok () t) :
    (execute_LOAD offset src dst (n == 4) n).run s = .ok (.Retire_Success ()) t := by
  have grant : ((PreSail.assert (n ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := by
    rcases width with rfl | rfl <;> rfl
  simp only [execute_LOAD, run_bind, run_pure, RETIRE_SUCCESS, grant]
  rw [rd]
  simp only [run_bind, wr, run_pure]

theorem executeShift (left : Bool) (s t : Machine) (src dst : regidx) (word : Address)
    (rd : (rX_bits src).run s = .ok word s)
    (wr : (wX_bits dst (if left then word <<< 8 else word >>> 8)).run s = .ok () t) :
    (execute_SHIFTIOP 8 src dst (if left then .SLLI else .SRLI)).run s =
      .ok (.Retire_Success ()) t := by
  cases left <;> simp only [if_true, Bool.false_eq_true, if_false, execute_SHIFTIOP, run_bind, run_pure, RETIRE_SUCCESS, rd] at wr ⊢
  all_goals
    erw [wr]

theorem executeBranch (s : Machine) (pc family target : Address)
    (atPC : s.regs.get? .PC = some pc) (familyRead : (rX_bits (.Regidx 5#5)).run s = .ok family s)
    (six : (rX_bits (.Regidx 28#5)).run s = .ok 6 s)
    (destination : pc + sign_extend (m := 64) 32#13 = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE 32 (.Regidx 28) (.Regidx 5) .BEQ).run s =
      .ok (.Retire_Success ()) (if family = 6#64 then put s .nextPC target else s) := by
  have branch := permit_jump s target aligned compressed
  by_cases take : family = 6#64 <;>
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, familyRead, six,
      RETIRE_SUCCESS, take, destination, branch]

end Libp2p.ShellSockaddr.RISCV64
