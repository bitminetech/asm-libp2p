import Models.PeerIdProtoGeometry
import UpstreamSHA.Proofs.ARM64.ImportedAccess
import Proofs.Baseline

namespace Libp2p.PeerIdProto

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (DataAccess)

def Within (q : Layout) (a : DataAccess) : Prop :=
  (∃ n : Nat, n + a.bytes ≤ q.above ∧ a.address = q.pack + word n) ∨
  (a.address = q.pack - 8 ∧ a.bytes = 8 ∧ 8 ≤ q.below) ∨
  (a.write = false ∧ ∃ n : Nat, n + a.bytes ≤ 152 ∧ a.address = q.transcript + word n) ∨
  (a.write = true ∧ ∃ n : Nat, n + a.bytes ≤ 56 ∧ a.address = q.dst + word n)

def Covered (q : Layout) (xs : List DataAccess) : Prop := ∀ a ∈ xs, Within q a

def Layout.localArea (q : Layout) : Region := ⟨q.pack,q.above⟩

def Frame (q : Layout) (s t : Crypto.Baseline.Memory) :=
  ∀ a, ¬q.state.Contains a → ¬q.owned.Contains a → ¬q.temporary.Contains a → t a = s a

def Agreement (q : Layout) (s : Arm64.Memory) (t : Crypto.Baseline.Memory) :=
  OutputMatches t q.dst (data s q.transcript)

def SamePlacement (q r : Layout) :=
  q.dst = r.dst ∧ q.transcript = r.transcript ∧ q.pack = r.pack

end Libp2p.PeerIdProto
