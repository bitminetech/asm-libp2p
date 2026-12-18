import Models.RandomBlockGeometry
import UpstreamSHA.Proofs.ARM64.ImportedAccess
import Proofs.Baseline

namespace Libp2p.RandomBlock

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (DataAccess)

def Within (q : Layout) (a : DataAccess) : Prop :=
  (∃ n : Nat, n + a.bytes ≤ q.above ∧ a.address = q.pack + word n) ∨
  (a.address = q.pack - 8 ∧ a.bytes = 8 ∧ 8 ≤ q.below) ∨
  (a.write = false ∧ ∃ n : Nat, n + a.bytes ≤ 40 ∧ a.address = q.drbg + word n) ∨
  (a.write = true ∧ a.bytes = 8 ∧ a.address = q.drbg + 32)

def Covered (q : Layout) (xs : List DataAccess) : Prop := ∀ a ∈ xs, Within q a

def Layout.localArea (q : Layout) : Region := ⟨q.pack,q.above⟩

def Frame (q : Layout) (s t : Crypto.Baseline.Memory) :=
  ∀ a, ¬q.state.Contains a → ¬q.owned.Contains a → ¬q.counter.Contains a → t a = s a

def Agreement (q : Layout) (s t : Arm64.Memory) :=
  OutputMatches t.read8 q.dst (seedAt s.read8 q.drbg) ∧
  t.read64 (q.drbg+32) = nextCount q s

def SamePlacement (q r : Layout) :=
  q.dst = r.dst ∧ q.drbg = r.drbg ∧ q.pack = r.pack

end Libp2p.RandomBlock
