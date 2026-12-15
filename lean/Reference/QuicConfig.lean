namespace Libp2p.QuicConfig

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Request := Nat → Word

/-- Output word by position in the 192-byte asm-quic configuration.
    The input indices are byte offsets in the fixed libp2p config. -/
def field (q : Request) : Nat → Word
  | 0 => 192
  | 1 => 1
  | 2 => q 8
  | 3 => q 16
  | 4 => q 24
  | 5 => q 32
  | 6 => q 40
  | 7 => q 88
  | 8 => q 96
  | 9 => q 712
  | 10 => q 720
  | 11 => q 184
  | 12 => q 728
  | 13 => q 736
  | 14 => q 744
  | 15 => q 752
  | 16 => q 768 + 16384
  | 17 => (q 704 >>> 1) &&& 1
  | 18 => q 760
  | _ => 0

def fill {M : Type} (store : M → Word → Word → M) (dst : Word) (q : Request) (m : M) : Nat → M
  | 0 => m
  | i+1 => store (fill store dst q m i) (dst + word (8*i)) (field q i)

def reference {M : Type} (store : M → Word → Word → M) (dst : Word) (q : Request) (m : M) :=
  fill store dst q m 24

end Libp2p.QuicConfig
