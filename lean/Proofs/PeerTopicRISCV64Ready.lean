import Proofs.HeapFreeRISCV64Memory
import Proofs.PeerTopicRISCV64Unique
import Proofs.PeerTopicRISCV64Control
import Proofs.ShellRoomRISCV64Steps
noncomputable section
namespace Libp2p.PeerTopic.RISCV64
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


theorem destAligned (e : Boundary c p s) : c.dst.toNat % 8 = 0 := by
  apply aligned_offset _ (cursor c.q) e.actionAligned
  have off : c.q.offset % 8 = 0 := e.valid.aligned
  have cnt : c.q.count % 8 = 0 := e.valid.whole
  simp [cursor,Nat.add_mod,off,cnt]

structure Inv (c : Call) (p : Mapping) (s t : Machine) (i : Nat) : Prop where
  live : Live c p s t 25
  src : t.regs.get? .x11 = some (c.topic+32)
  idx : t.regs.get? .x12 = some (word i)
  len : t.regs.get? .x13 = some (word c.q.n)
  dst : t.regs.get? .x15 = some (c.dst+40)
  frozen : SameOn p s t c.name

def Final (c : Call) (p : Mapping) (s t : Machine) (v : Word) (m : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x10 = some v ∧ t.mem = m.mem

theorem storeEq {m : Machine} (h : t.mem = m.mem) (a v : Word) (p : Mapping) :
    (storeWord p t a v).mem = (storeWord p m a v).mem :=
  VarintLength.RISCV64.patchWord_mem_congr _ _ _ _ h

end Libp2p.PeerTopic.RISCV64
