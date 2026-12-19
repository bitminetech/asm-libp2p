import Proofs.FanoutMaintainX86_64Resume

namespace Libp2p.FanoutMaintain.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


theorem listOffset (j : Nat) : word j <<< (2 : Nat) = word (4*j) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,Nat.mul_comm 4]
  simp only [word,BitVec.ofNat_mul]
  rfl

theorem lookup (a : Args) (i : Index) :
    a.column + i.setWidth 64 * word a.q.stride = a.flags i.toNat := by
  unfold Args.flags Candidates.entry
  change _ = a.column + word (a.q.stride * i.toNat)
  rw [Nat.mul_comm]
  simp only [word,BitVec.ofNat_mul,BitVec.ofNat_toNat]

theorem succWord (j : Nat) : word j + 1 = word (j+1) := by
  simp [word,BitVec.ofNat_add]

theorem itemRead (t : Cpu) (x : Word) (y : Index)
    (h : (view t.mem).read32 x = y) (w : Word) :
    Value.writeView .d w (t.mem.readSize .d x) = y.setWidth 64 := by
  change Value.trunc .d (t.mem.readSize .d x) = _
  rw [Crypto.X86_64.trunc32,byteView_read32]
  rw [← h]
  rfl

end Libp2p.FanoutMaintain.X86_64
