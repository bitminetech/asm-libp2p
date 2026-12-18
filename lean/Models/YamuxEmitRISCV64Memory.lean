import Models.YamuxEmitRISCV64Trace
import Requirements.YamuxEmitMemory
noncomputable section
namespace Libp2p.YamuxEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

def putBytes (p : Mapping) (m : Machine) (x : Word) : List (BitVec 8) → Machine
  | [] => m
  | b::bs => putBytes p (MsPut.RISCV64.writeByte p m x b) (x+1) bs

def writer (p : Mapping) (a : Addresses) : Writer Machine where
  store := (ChunkTake.RISCV64.storeWord p)
  put := putBytes p
  consume := fun m d t => ChunkTake.reference ((fun t => (p.view t).byteAt) m) (MsPut.RISCV64.writeByte p) (ChunkTake.RISCV64.storeWord p) id a.state a.args d t m

def Agree (p : Mapping) (P : Word → Prop) (m n : Machine) :=
  ∀ x : Word, (∀ y, P y → x ≠ p.physical y) → n.mem[x.toNat]? = m.mem[x.toNat]?

end Libp2p.YamuxEmit.RISCV64
