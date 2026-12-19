import Models.OnDisconnectHistory
import Models.OnDisconnectRISCV64Sites
noncomputable section

namespace Libp2p.OnDisconnect.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def Call.peerSearch (c : Call) : Peer.RISCV64.Call :=
  ⟨c.search,c.a.state,c.a.input,c.frame+48,c.frame,c.searchRet,c.a.extent,c.a.q.peers,
    word (Slot.lookup (Peer.slotTable c.a.q.peers) c.a.q.headers c.a.q.handle)⟩

structure TableInput (c : Call) (p : Mapping) (t : Machine) : Prop where
  handle : loadWord p t c.a.input = c.a.q.handle
  header : ∀ n, n + 8 ≤ c.a.extent →
    loadWord p t (c.a.state + word n) = c.a.q.headers n
  candidate : Slot.low32 c.a.q.handle < Slot.countWord (Peer.slotTable c.a.q.peers) →
    loadWord p t (c.a.state + Slot.offsetWord (Peer.slotTable c.a.q.peers) c.a.q.handle) =
      c.a.q.headers (Slot.offsetWord (Peer.slotTable c.a.q.peers) c.a.q.handle).toNat

def SearchEnvironment (c : Call) (p : Mapping) (s : Machine) :=
  ∀ t : Machine, Stable p s t → Same c p s t → SearchSite c t →
    initial c.a (view p s) (project c.a (view p t)) →
    Peer.RISCV64.Entry c.peerSearch p t ∧ TableInput c p t ∧
    ∀ x, c.peerSearch.frame.Contains x → c.nested x

structure SearchRun (c : Call) (p : Mapping) (t u : Machine) : Prop where
  entry : Peer.RISCV64.Entry c.peerSearch p t
  site : SearchSite c t
  input : TableInput c p t
  ran : Peer.RISCV64.Run c.peerSearch p t u


end Libp2p.OnDisconnect.RISCV64
