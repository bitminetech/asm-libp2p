import Models.CheckEventRoute

namespace Libp2p.CheckEvent

structure Args where
  input : Word
  bound : Word
  state : Word
  q : Input

def covers (p : Word) (size : Nat) (x : Word) := ∃ i, i < size ∧ x = p + word i
def disjoint (p : Word) (size : Nat) (r : Word) (n : Nat) :=
  ∀ x, covers p size x → ¬covers r n x

def Args.buffers (a : Args) : List (Word × Nat) :=
  [(a.input,a.q.extent.toNat), (a.bound,8), (a.state,2048)]

def Args.data (a : Args) (x : Word) :=
  covers a.input a.q.extent.toNat x ∨ covers a.bound 8 x ∨ covers a.state 2048 x

def Args.readable (a : Args) (x : Word) :=
  x = a.bound ∨
  (∃ i, i+8 ≤ a.q.extent.toNat ∧ i%8 = 0 ∧ x = a.input + word i) ∨
  (∃ i, i+8 ≤ 2048 ∧ i%8 = 0 ∧ x = a.state + word i)

structure Geometry (a : Args) : Prop where
  spans : ∀ p n, (p,n) ∈ a.buffers → p.toNat + n ≤ 2^64
  aligned : ∀ p n, (p,n) ∈ a.buffers → p.toNat % 8 = 0

def Seen (q : Input) (b : Gate) := ∃ xs, Walk q .g0 xs b

/-- Public control fields are borrowed only on the prefix that needs them.
    A truncated record need not expose its missing fields. Unused payload and
    node secrets do not occur in these equalities. -/
structure Inputs (a : Args) (read : Word → Word) (byteAt : Word → Byte) : Prop where
  extent : read a.bound = a.q.extent
  family : Seen a.q .address → 56 ≤ a.q.extent.toNat → read (a.input + 24) = a.q.event 24
  port : Seen a.q .address → 56 ≤ a.q.extent.toNat → read (a.input + 32) = a.q.event 32
  owns2_2 : Seen a.q (.g2) →
    enabled a.q (.g2) → read (a.input + word 0) = a.q.event 0
  owns7_7 : Seen a.q (.g7) →
    enabled a.q (.g7) → read (a.input + word 8) = a.q.event 8
  owns22_22 : Seen a.q (.g22) →
    enabled a.q (.g22) → read (a.input + word 24) = a.q.event 24
  owns38_38 : Seen a.q (.g38) →
    enabled a.q (.g38) → read (a.input + word 56) = a.q.event 56
  owns40_40 : Seen a.q (.g40) →
    enabled a.q (.g40) → read (a.input + word 112) = a.q.event 112
  owns43_43 : Seen a.q (.g43) →
    enabled a.q (.g43) → read (a.state + word 1520) = a.q.state 1520
  owns53_53 : Seen a.q (.g53) →
    enabled a.q (.g53) → read (a.input + word 32) = a.q.event 32
  owns60_60 : ∀ off n : Nat, Seen a.q (.g60 off n) →
    enabled a.q (.g60 off n) → read (a.input + word off) = a.q.event off
  owns65_65 : ∀ off n pos len : Nat, Seen a.q (.g65 off n pos len) →
    enabled a.q (.g65 off n pos len) → byteAt (a.input + word pos) = a.q.octet pos
  owns78_78 : Seen a.q (.g78) →
    enabled a.q (.g78) → read (a.input + word 24) = a.q.event 24
  owns90_90 : Seen a.q (.g90) →
    enabled a.q (.g90) → read (a.input + word 16) = a.q.event 16
  owns98_98 : Seen a.q (.g98) →
    enabled a.q (.g98) → read (a.input + word 16) = a.q.event 16
  owns107_107 : Seen a.q (.g107) →
    enabled a.q (.g107) → read (a.input + word 16) = a.q.event 16
  owns110_110 : Seen a.q (.g110) →
    enabled a.q (.g110) → read (a.input + word 56) = a.q.event 56
  owns115_117 : Seen a.q (.g115) →
    enabled a.q (.g115) → read (a.state + word 696) = a.q.state 696
  owns115_118 : Seen a.q (.g115) →
    enabled a.q (.g115) → read (a.input + word 64) = a.q.event 64
  owns125_125 : Seen a.q (.g125) →
    enabled a.q (.g125) → read (a.input + word 24) = a.q.event 24
  owns132_132 : Seen a.q (.g132) →
    enabled a.q (.g132) → read (a.input + word 24) = a.q.event 24
  owns143_143 : Seen a.q (.g143) →
    enabled a.q (.g143) → read (a.input + word 16) = a.q.event 16
  owns152_152 : Seen a.q (.g152) →
    enabled a.q (.g152) → read (a.input + word 16) = a.q.event 16
  owns155_155 : Seen a.q (.g155) →
    enabled a.q (.g155) → read (a.state + word 1216) = a.q.state 1216
  owns158_158 : Seen a.q (.g158) →
    enabled a.q (.g158) → read (a.input + word 24) = a.q.event 24
  owns166_166 : Seen a.q (.g166) →
    enabled a.q (.g166) → read (a.input + word 16) = a.q.event 16
  owns175_175 : Seen a.q (.g175) →
    enabled a.q (.g175) → read (a.input + word 24) = a.q.event 24
  owns180_180 : Seen a.q (.g180) →
    enabled a.q (.g180) → read (a.state + word 688) = a.q.state 688
  owns180_183 : Seen a.q (.g180) →
    enabled a.q (.g180) → read (a.input + word 32) = a.q.event 32
  owns186_188 : Seen a.q (.g186) →
    enabled a.q (.g186) → read (a.input + word 40) = a.q.event 40
  owns191_193 : Seen a.q (.g191) →
    enabled a.q (.g191) → read (a.input + word 48) = a.q.event 48
  owns200_200 : Seen a.q (.g200) →
    enabled a.q (.g200) → read (a.input + word 24) = a.q.event 24
  owns203_203 : Seen a.q (.g203) →
    enabled a.q (.g203) → read (a.input + word 32) = a.q.event 32
  owns212_212 : Seen a.q (.g212) →
    enabled a.q (.g212) → read (a.state + word 1520) = a.q.state 1520
  owns215_215 : Seen a.q (.g215) →
    enabled a.q (.g215) → read (a.input + word 56) = a.q.event 56

end Libp2p.CheckEvent
