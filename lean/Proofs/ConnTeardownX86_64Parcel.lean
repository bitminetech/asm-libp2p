import Proofs.ConnTeardownX86_64Scratch
import Proofs.ConnTeardownParcel

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem remember (e : Boundary rights c s) {w : Nat → Option Word}
    (h : Tracked c.a c.frame m n w) (k : Nat) (v : Word) (lo : 56 ≤ k) (hi : k < 240)
    (al : k % 8 = 0) :
    Tracked c.a c.frame m (n.write64 (c.frame+word k) v) (updateWord w k v) := by
  have loc : c.localWord (c.frame+word k) := ⟨k,by omega,hi,al,rfl⟩
  constructor
  · exact h.1.trans (fun y hy => Except.store _ _ _ y (fun hx =>
      e.stackApart y (e.slot _ loc _ hx) hy))
  intro j u eq
  unfold updateWord at eq
  split at eq
  · rename_i same
    subst j
    obtain rfl := Option.some.inj eq
    exact ⟨lo,hi,al,savedHere _ _ _⟩
  · rename_i ne
    obtain ⟨jl,jh,ja,old⟩ := h.2 _ _ eq
    refine ⟨jl,jh,ja,Eq.trans (savedWord e _ _ _ _ loc ⟨j,by omega,jh,ja,rfl⟩ ?_) old⟩
    intro bad
    have same : word k = word j := by simpa using bad
    have eqn := congrArg BitVec.toNat same
    simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k < 2^64 by omega),
      Nat.mod_eq_of_lt (show j < 2^64 by omega)] at eqn
    omega

end Libp2p.ConnTeardown.X86_64
