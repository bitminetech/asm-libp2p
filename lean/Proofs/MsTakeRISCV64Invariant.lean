import Proofs.MsTakeRISCV64Fill
import Proofs.VarintGetRISCV64Steps
import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.MsTakeRISCV64Control
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.MsTake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30 reg31 put31)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {i j : Fin 56}


def stagePC : Stage → Fin 56
  | .outer => 8
  | .scan _ _ => 20
  | .check _ _ => 38
  | .report _ _ => 52

def updated : Stage → Option Nat
  | .report w _ => w
  | _ => none

def atStage (t : Machine) : Stage → Prop
  | .outer => True
  | .scan k a => t.regs.get? .x5 = some (word k) ∧ t.regs.get? .x6 = some (word (7*k)) ∧ t.regs.get? .x7 = some a
  | .check k v => t.regs.get? .x5 = some (word k) ∧ t.regs.get? .x7 = some v
  | .report _ o => t.regs.get? .x31 = some o.code

structure Inv (c : Call) (p : Mapping) (s t : Machine) (j : Nat) (f : Stage) : Prop where
  live : Live c p s t (stagePC f)
  mem : t.mem = (finish (storeWord p) (data c p s j) c.state (updated f)).mem
  r10 : t.regs.get? .x10 = some (c.state)
  r11 : t.regs.get? .x11 = some (source c.q c.request)
  r12 : t.regs.get? .x12 = some (c.actions)
  r13 : t.regs.get? .x13 = some (word j)
  r14 : t.regs.get? .x14 = some (word (size c.q j))
  r15 : t.regs.get? .x15 = some (word c.q.incoming.length)
  r16 : t.regs.get? .x16 = some (word c.q.capacity)
  r17 : t.regs.get? .x17 = some (buffer c.state)
  r29 : t.regs.get? .x29 = some (10#64)
  regs : atStage t f

theorem fromMemory (e : Boundary c p s) {j : Nat} (h : Fits c.q j) (more : j < c.q.incoming.length)
    (mem : t.mem = (data c p s j).mem) :
    (p.view t).byteAt (source c.q c.request + word j) = byteAt c.q.incoming j :=
  (viewEq p mem _).trans (sourceByte e h more)

theorem fromBuffer (e : Boundary c p s) {j k : Nat} (h : Fits c.q j) (inside : k < size c.q j)
    (mem : t.mem = (data c p s j).mem) :
    (p.view t).byteAt (buffer c.state + word k) = byteAt (prefixBytes c.q j) k :=
  (viewEq p mem _).trans (savedByte e h k inside)

theorem fromEnd (e : Boundary c p s) {j k : Nat} (h : Fits c.q j) (pos : 0 < size c.q j)
    (mem : t.mem = (storeWord p (data c p s j) (c.state+16) (word k)).mem) :
    (p.view t).byteAt (buffer c.state + word (size c.q j-1)) = byteAt (prefixBytes c.q j) (size c.q j-1) := by
  have := h.2
  exact (viewEq p mem _).trans ((clearHeader e _ (k:=16) (i:=size c.q j-1)
    (by omega) (by decide) (.inr (.inl rfl)) (word k)).trans (savedByte e h _ (by omega)))

theorem finalAddress (a : Word) {n : Nat} (pos : 0 < n) :
    a + word n + 23#64 = buffer a + word (n-1) := by
  rw [BitVec.add_assoc,BitVec.add_comm (word n),← BitVec.add_assoc]; exact lastAddress _ pos

theorem nextData {j : Nat} (mem : t.mem = (data c p s j).mem) :
    (storeWord p (storeByte p t (buffer c.state+word (size c.q j)) (byteAt c.q.incoming j))
      (c.state+8) (word (size c.q j)+1)).mem = (data c p s (j+1)).mem := by
  rw [data,fill,show size c.q (j+1) = size c.q j+1 by simp [size,Nat.add_assoc],nextIndex]
  exact storeEq (byteEq mem _ _ p) _ _ p

theorem hiByte (x : Byte) : ((x.setWidth 64 &&& 128#64) ≠ 0#64) ↔ ¬x.toNat < 128 := by
  decide +revert +kernel

end Libp2p.MsTake.RISCV64
