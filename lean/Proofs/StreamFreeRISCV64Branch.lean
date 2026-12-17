import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.StreamFreeRISCV64Calls
import Proofs.RoomRISCV64Steps
import Proofs.CheckAddrRISCV64Steps
import Proofs.GossipOutReadyRISCV64Flags
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.StreamFree.RISCV64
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

variable {i j : Fin 76}

theorem branch30 (e : Boundary c p s) (l : Live c p s t 30) {x : Address}
    (left : t.regs.get? .x12 = some x) :
    let m := prepared c.base 30 t
    (executeScalar (siteAt 30).scalar).run m = .ok (.Retire_Success ())
      (if x = 0 then put m .nextPC (sitePC c.base 34) else m) := by
  let m := prepared c.base 30 t
  have cur : m.regs.get? .PC = some (sitePC c.base 30) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 30 + sign_extend (m := 64) (16#13) = sitePC c.base 34 := by
    change c.base + 120#64 + (16#64) = c.base + 136#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 34) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 136 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg12 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ 0 (.Regidx 12) (.Regidx 0)
    (16#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch53 (e : Boundary c p s) (l : Live c p s t 53) {x : Address}
    (left : t.regs.get? .x12 = some x) :
    let m := prepared c.base 53 t
    (executeScalar (siteAt 53).scalar).run m = .ok (.Retire_Success ())
      (if x = 0 then put m .nextPC (sitePC c.base 72) else m) := by
  let m := prepared c.base 53 t
  have cur : m.regs.get? .PC = some (sitePC c.base 53) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 53 + sign_extend (m := 64) (76#13) = sitePC c.base 72 := by
    change c.base + 212#64 + (76#64) = c.base + 288#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 72) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 288 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg12 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ 0 (.Regidx 12) (.Regidx 0)
    (76#13) _ cur lhs rfl dest aligned (e.profile _ prep).1


def mask (q : Request) (x : Word) := 0#64 - Room.RISCV64.borrow (x ^^^ index q) 1

theorem maskEq (q : Request) (x : Word) : mask q x = if x = index q then -1 else 0 := by
  have zero : x ^^^ index q < 1#64 ↔ x = index q := by
    rw [← BitVec.xor_eq_zero_iff]
    bv_omega
  simp [mask,Room.RISCV64.borrow,zero]
  split <;> rfl

theorem orMask (q : Request) (x : Word) : x ||| mask q x = disconnect q x := by
  rw [maskEq,disconnect]
  split <;> simp
  exact BitVec.or_allOnes

theorem maskFlags (q : Request) :
    q.flags &&& ((mask q q.outbound &&& 14) ^^^ (-1)) = readiness q := by
  rw [maskEq,readiness]
  split <;> simp
  exact BitVec.and_allOnes

theorem changed (e : Boundary c p s) (d : Delta p c.edits (spills c p s) t)
    {a : Address} (ok : c.writable a) (v : Word) (fit : ∀ j < 8, c.edits (address a j)) :
    Delta p c.edits (spills c p s) (storeWord p t a v) := Delta.word e d ok fit v

theorem atState (e : Boundary c p s) {a : Address} (i : Nat)
    (hi : i+8 ≤ c.q.extent) (al : i % 8 = 0) (eq : a = c.state+word i) :
    c.writable a ∧ ∀ j < 8, c.edits (address a j) :=
  ⟨.inr ⟨i,al,hi,eq⟩,by rw [eq]; exact fun j hj => .inl (stateByte e hi j hj)⟩

end Libp2p.StreamFree.RISCV64
