import Proofs.HeapFreeRISCV64Memory
import Proofs.QuicConfigRISCV64Unique
import Proofs.QuicConfigRISCV64Recorded
import Proofs.QuicConfigReference
import Proofs.ShellRoomRISCV64Steps
noncomputable section
namespace Libp2p.QuicConfig.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem sameRead (p : Mapping) (eq : t.mem = u.mem) : loadWord p t = loadWord p u :=
  HeapFree.RISCV64.sameRead p eq

theorem footprintStep (e : Boundary c p s) (f : Footprint c p s t)
    {a : Address} (w : c.writable a) (x : Word) : Footprint c p s (storeWord p t a x) := by
  intro b hb
  refine Eq.trans ?_ (f b hb)
  apply ShellPollSet.RISCV64.patchWord_outside
  intro i hi eq
  exact hb _ (wordOwned e w i hi) (eq.trans (e.contiguous _ w i hi).symm)


def stage (c : Call) (p : Mapping) (s : Machine) (j : Nat) :=
  fill (storeWord p) c.dst c.q s j

structure Ready (c : Call) (p : Mapping) (s t : Machine) (i : Fin 50) (j : Nat) : Prop where
  live : Live c p s t i
  st : t.regs.get? .x10 = some c.state
  out : t.regs.get? .x11 = some c.dst
  mem : t.mem = (stage c p s j).mem

theorem readStage (e : Boundary c p s) (j : Nat) (hj : j ≤ 24)
    (k : Nat) (hk : k % 8 = 0) (lim : k < 776) :
    loadWord p (stage c p s j) (c.state + word k) = c.q k := by
  induction j with
  | zero => exact e.inputs k hk lim
  | succ j ih =>
    unfold stage
    rw [fill]
    refine Eq.trans ?_ (ih (by omega))
    apply mapped_outside_word
    intro i hi l hl eq
    have ok : c.writable (c.dst + word (8*j)) := ⟨j,by omega,rfl⟩
    refine e.apart _ (wordOwned e ok l hl) _ (.inr (.inl ?_)) (eq.trans (e.contiguous _ ok l hl).symm)
    unfold word
    rw [address_offset]
    exact region_contains_offset _ e.cfgValid _ (show k + i < 776 by omega)

theorem memory (e : Boundary c p s) (j : Nat) (h : j ≤ 24) : Footprint c p s (stage c p s j) := by
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih =>
    unfold stage
    rw [fill]
    exact footprintStep e (ih (by omega)) ⟨j,by omega,rfl⟩ _

def Final (c : Call) (p : Mapping) (s t : Machine) (v : Word) (m : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x10 = some v ∧ t.mem = m.mem

theorem storeEq {m : Machine} (h : t.mem = m.mem) (a v : Word) (p : Mapping) :
    (storeWord p t a v).mem = (storeWord p m a v).mem :=
  VarintLength.RISCV64.patchWord_mem_congr _ _ _ _ h

theorem execute_srli (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value >>> (1 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 1 src dst .SRLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_right value
      (Sail.BitVec.extractLsb (1 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value >>> (1 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl

theorem execute_slli (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value <<< (14 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 14 src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_left value
      (Sail.BitVec.extractLsb (14 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value <<< (14 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl

end Libp2p.QuicConfig.RISCV64
