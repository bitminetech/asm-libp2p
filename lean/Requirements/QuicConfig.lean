import Reference.QuicConfig

namespace Libp2p.QuicConfig

def Valid (q : Request) := 65536 ≤ (q 768).toNat ∧ (q 768).toNat ≤ 2^30
def Inputs (load : Word → Word) (cfg : Word) (q : Request) :=
  ∀ i : Nat, i % 8 = 0 → i < 776 → load (cfg + word i) = q i

def Outcome (q : Request) :=
  field q 0 = 192 ∧ field q 1 = 1 ∧
  (∀ i < 4, field q (3+i) = q (16+8*i)) ∧
  (field q 16).toNat = (q 768).toNat + 16384 ∧
  field q 17 = (q 704 >>> 1) &&& 1 ∧
  (∀ i, 19 ≤ i → i < 24 → field q i = 0)

end Libp2p.QuicConfig
