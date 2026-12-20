import Models.RpcPartialRISCV64Sites
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def Call.hashInput (c : Call) (bs : List UInt8) : Hash.RISCV64.Call :=
  ⟨c.digest,c.digestRet,c.frame+208,c.frame+192,c.frame+200,bs⟩


def DigestEnvironment (c : Call) (p : Mapping) (s : Machine) :=
  ∀ (bs : List UInt8), bs.length ≤ 256 → ∀ t : Machine, Stable p s t → Same c p s t →
    DigestSite c t → (view p t).read64 (c.frame+192) = word bs.length →
    (∀ j < bs.length, (view p t).read8 (c.frame+208+word j) = (bs[j]?.getD 0).toBitVec) →
    Hash.RISCV64.Entry (c.hashInput bs) p t

structure DigestRun (c : Call) (p : Mapping) (bs : List UInt8) (t u : Machine) : Prop where
  entry : Hash.RISCV64.Entry (c.hashInput bs) p t
  site : DigestSite c t
  ran : Hash.RISCV64.Run (c.hashInput bs) t u

end Libp2p.RpcPartial.RISCV64
