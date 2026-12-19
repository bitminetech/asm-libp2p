import Models.OnDialFailedHistory
import Models.OnDialFailedRISCV64Sites
noncomputable section

namespace Libp2p.OnDialFailed.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def Call.lookup (c : Call) : Conn.RISCV64.Call :=
  ⟨c.search,c.a.state,c.a.input,c.frame+48,c.frame,c.searchRet,c.a.extent,c.a.q.lookup.geometry⟩

structure TableInput (c : Call) (p : Mapping) (t : Machine) : Prop where
  handle : loadWord p t c.a.input = c.a.q.lookup.handle
  header : ∀ n, n + 8 ≤ c.a.extent →
    loadWord p t (c.a.state + word n) = c.a.q.lookup.header n
  candidate : Slot.low32 c.a.q.lookup.handle < Slot.countWord (Conn.slotTable c.a.q.lookup.geometry) →
    loadWord p t (c.a.state + Slot.offsetWord (Conn.slotTable c.a.q.lookup.geometry) c.a.q.lookup.handle) =
      c.a.q.lookup.header (Slot.offsetWord (Conn.slotTable c.a.q.lookup.geometry) c.a.q.lookup.handle).toNat

def SearchEnvironment (c : Call) (p : Mapping) (s : Machine) :=
  ∀ t : Machine, Stable p s t → Same c p s t → SearchSite c t →
    initial c.a (view p s) (project c.a (view p t)) →
    Conn.RISCV64.Entry c.lookup p t ∧ TableInput c p t ∧
    ∀ x, c.lookup.frame.Contains x → c.nested x

structure SearchRun (c : Call) (p : Mapping) (t u : Machine) : Prop where
  entry : Conn.RISCV64.Entry c.lookup p t
  site : SearchSite c t
  input : TableInput c p t
  ran : Conn.RISCV64.Run c.lookup p t u


end Libp2p.OnDialFailed.RISCV64
