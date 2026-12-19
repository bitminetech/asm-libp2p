import Proofs.FanoutMaintainRISCV64Resume
import Proofs.ShellSizeRISCV64Steps
noncomputable section

namespace Libp2p.FanoutMaintain.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


theorem listOffset (j : Nat) : word j <<< (2 : Nat) = word (4*j) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,Nat.mul_comm 4]
  simp only [word,BitVec.ofNat_mul]
  rfl

theorem lookup (a : Args) (i : Index) :
    a.column + i.setWidth 64 * word a.q.stride = a.flags i.toNat := by
  unfold Args.flags Candidates.entry
  change _ = a.column + word (a.q.stride * i.toNat)
  rw [Nat.mul_comm]
  simp only [word,BitVec.ofNat_mul,BitVec.ofNat_toNat]

theorem succWord (j : Nat) : word j + 1 = word (j+1) := by
  simp [word,BitVec.ofNat_add]
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
theorem execute_load32 (s : Machine) (src dst : regidx)
    (word : BitVec 32) (after : Machine)
    (target : (wX_bits dst (word.setWidth 64)).run s = .ok () after)
    (read : (vmem_read src (sign_extend (m := 64) (0 : BitVec 12)) 4 (.Load .Data) false false false).run s = .ok (.Ok word) s) :
    (execute_LOAD 0 src dst true 4).run s = .ok (.Retire_Success ()) after := by
  have asserted : ((LeanRV64D.assert (4 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  have extension : extend_value true word = word.setWidth 64 := rfl
  simp only [execute_LOAD, run_bind, asserted, read, extension, target, run_pure, RETIRE_SUCCESS]


theorem Live.item {j : Nat} (l : Live c p s t 92) (e : Boundary c p s) (hk : j < c.a.q.count)
    (pointer : t.regs.get? .x6 = some (c.a.item j))
    (value : (view p t).read32 (c.a.item j) = permuted c.a.q j) :
    let n := advanceRegister c.base 92 t .x6 ((permuted c.a.q j).setWidth 64)
    Edge c 92 t n ∧ Live c p s n 93 := by
  apply l.writeReg e .x6 _ rfl (by decide) rfl
  let m := prepared c.base 92 t
  have st : Stable p s m := l.stable.put .nextPC _ rfl
  have grant : c.access (c.a.item j) 4 := .inr ⟨rfl,j,hk,rfl⟩
  obtain ⟨status,mode,h1,h2,h3,h4⟩ := e.dataProfile m st
  have ram := Candidates.RISCV64.OnBoard.phase_vmem_from_RAM (.Regidx 6) status mode h1 h2 h3 h4
    (e.read m st _ 4 grant).ordinary (e.readAligned _ _ grant)
    (reg6 m _ ((prepare_read (by decide)).trans pointer))
    (show c.a.item j + sign_extend (m:=64) (0#12) = c.a.item j by
      change c.a.item j + 0#64 = _
      simp) (e.readUnmasked m st _ 4 grant)
  have data : mappedBytes (p.view m) (c.a.item j) 4 = permuted c.a.q j := (peerView p t _).trans value
  rw [data] at ram
  exact execute_load32 m _ _ _ _ (put6 m _) ram

end Libp2p.FanoutMaintain.RISCV64
