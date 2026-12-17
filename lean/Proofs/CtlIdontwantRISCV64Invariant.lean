import Proofs.CtlIdontwantReference
import Proofs.VarintGetRISCV64Steps
import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.CtlIdontwantRISCV64Control
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.CtlIdontwant.RISCV64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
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

variable {i j : Fin 120}

theorem Live.loadByte {i j : Fin 120} (l : Live c p s t i) (e : Boundary c p s)
    {a ptr : Word} {x : Byte} (imm : BitVec 12)
    (shape : (siteAt i).scalar = .LOAD (imm,.Regidx 5,.Regidx 16,true,1))
    (ok : c.readable a 1) (effective : ptr + sign_extend (m := 64) imm = a)
    (known : t.regs.get? .x5 = some ptr) (value : (p.view t).byteAt a = x)
    (seq : sequentialTarget 0 i = sitePC 0 j) :
    let n := advanceRegister c.base i t .x16 (x.setWidth 64)
    Edge c i t n ∧ Live c p s n j := by
  apply l.writeReg e _ _ rfl (by decide) seq
  let m := prepared c.base i t
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  obtain ⟨status,mode,ms,mprv,user,trans⟩ := e.dataProfile _ prep
  have mapped := byte_vmem_from_RAM status mode ms mprv user trans (e.read m prep a 1 ok).ordinary
  have access := IdLess.RISCV64.vmem_read_address (reg5 m _ ((prepare_read (by decide)).trans known))
    effective (e.readUnmasked _ prep a 1 ok) mapped
  rw [shape,← value]
  exact IdLess.RISCV64.execute_load_byte m imm (.Regidx 5) (.Regidx 16) _ _ (put16 m _) access

theorem execute_srli (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value >>> (3 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 3 src dst .SRLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_right value
      (Sail.BitVec.extractLsb (3 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value >>> (3 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl


def stagePC : Stage → Fin 120
  | .initial => 14
  | .scan _ _ _ => 17
  | .parsed _ _ => 32
  | .fixed _ _ _ _ => 56
  | .report _ => 83

def atStage (c : Call) (t : Machine) (n : Nat) : Stage → Prop
  | .initial => t.regs.get? .x13 = some (word n) ∧ t.regs.get? .x28 = some (word c.q.input.length) ∧ t.regs.get? .x29 = some (0#64)
  | .scan k j a => t.regs.get? .x13 = some (word n) ∧ t.regs.get? .x28 = some (word c.q.input.length) ∧ t.regs.get? .x29 = some (k) ∧ t.regs.get? .x14 = some (word (7*j)) ∧ t.regs.get? .x15 = some (a)
  | .parsed k a => t.regs.get? .x13 = some (word n) ∧ t.regs.get? .x28 = some (word c.q.input.length) ∧ t.regs.get? .x29 = some (k) ∧ t.regs.get? .x15 = some (a)
  | .fixed k w j a => t.regs.get? .x13 = some (word n) ∧ t.regs.get? .x28 = some (word (8*w)) ∧ t.regs.get? .x29 = some (k) ∧ t.regs.get? .x14 = some (word (8*j)) ∧ t.regs.get? .x15 = some (a)
  | .report o => t.regs.get? .x28 = some (o.found) ∧ t.regs.get? .x29 = some (o.key) ∧ t.regs.get? .x14 = some (o.value) ∧ t.regs.get? .x15 = some (o.length) ∧ t.regs.get? .x13 = some (o.next)

structure Inv (prev : Word) (z : Machine) (c : Call) (p : Mapping) (s t : Machine) (n : Nat) (f : Stage) : Prop where
  live : Live c p s t (stagePC f)
  mem : t.mem = z.mem
  src : t.regs.get? .x10 = some (source c.q c.request)
  io : t.regs.get? .x11 = some c.actions
  lastVal : t.regs.get? .x12 = some prev
  regs : atStage c t n f

theorem viewEq {m : Machine} (p : Mapping) (h : t.mem = m.mem) (x : Word) :
    (p.view t).byteAt x = (p.view m).byteAt x := by
  simp [Placement.view,h]


end Libp2p.CtlIdontwant.RISCV64
