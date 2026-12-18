import Models.ReseedGeometry
import UpstreamSHA.Proofs.ARM64.ImportedAccess
import Proofs.Baseline

namespace Libp2p.Reseed

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (DataAccess)

def Within (q : Layout) (a : DataAccess) : Prop :=
  (∃ n : Nat, n + a.bytes ≤ q.above ∧ a.address = q.pack + word n) ∨
  (a.address = q.pack - 8 ∧ a.bytes = 8 ∧ 8 ≤ q.below) ∨
  (a.write = false ∧ ∃ n : Nat, n + a.bytes ≤ 32 ∧
    (a.address = q.key + word n ∨ a.address = q.entropy + word n))

def Covered (q : Layout) (xs : List DataAccess) : Prop := ∀ a ∈ xs, Within q a

def Layout.localArea (q : Layout) : Region := ⟨q.pack,q.above⟩

def Frame (q : Layout) (s t : Crypto.Baseline.Memory) :=
  Crypto.Baseline.PreservedOutside s t q.state q.owned

def Agreement (q : Layout) (s t : Crypto.Baseline.Memory) :=
  OutputMatches t q.key (blockAt s q.key) (blockAt s q.entropy)

def SamePlacement (q r : Layout) :=
  q.key = r.key ∧ q.entropy = r.entropy ∧ q.pack = r.pack

end Libp2p.Reseed
