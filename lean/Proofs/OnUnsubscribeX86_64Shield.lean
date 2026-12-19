import Models.OnUnsubscribeX86_64Calls
import Proofs.OnUnsubscribeX86_64Position

namespace Libp2p.OnUnsubscribe.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {i j : Nat}

theorem nestedStack (h : c.nested x) : c.stackBytes x := covers.within h (by decide)

def Beyond (c : Call) (m n : Arm64.Memory) :=
  ∀ x, ¬(c.nested x ∨ c.a.writes x) → n.read8 x = m.read8 x

theorem shield (e : Boundary rights c s) (h : Beyond c m n) (k : Nat)
    (slot : c.localWord (c.frame + word k)) (fit : k+8 ≤ 128) :
    n.read64 (c.frame + word k) = m.read64 (c.frame + word k) := by
  apply Unchanged.whole
  intro y hy
  apply h
  rintro (hn|hw)
  · exact e.splitStack y (hy.slice (by omega)) hn
  · exact e.stackApart _ (e.slot _ slot y hy) (Args.writesData hw)

theorem Slots.keep (e : Boundary rights c s) (f : Slots c s m) (h : Beyond c m n) :
    Slots c s n := by
  refine ⟨?_ ,?_ ⟩
  · exact (shield e h 16 (.inl rfl) (by decide)).trans f.state
  · exact (shield e h 112 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (by decide)).trans f.now

theorem Pending.keep (e : Boundary rights c s) (f : Pending c m i j) (h : Beyond c m n) :
    Pending c n i j := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · exact (shield e h 24 (.inr (.inl rfl)) (by decide)).trans f.place
  · exact (shield e h 88 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (by decide)).trans f.which
  · exact (shield e h 72 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by decide)).trans f.offset
  · exact (shield e h 56 (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (by decide)).trans f.first
  · exact (shield e h 64 (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by decide)).trans f.total
  · exact (shield e h 40 (.inr (.inr (.inr (.inl rfl)))) (by decide)).trans f.stride
  · exact (shield e h 96 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (by decide)).trans f.time
  · exact (shield e h 104 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (by decide)).trans f.duration
  · exact (shield e h 32 (.inr (.inr (.inl rfl))) (by decide)).trans f.cellPos
  · exact (shield e h 48 (.inr (.inr (.inr (.inr (.inl rfl))))) (by decide)).trans f.remaining
  · exact (shield e h 80 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (by decide)).trans f.peer

theorem Broadcast.keep (e : Boundary rights c s) (f : Broadcast c m i) (h : Beyond c m n) :
    Broadcast c n i := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · exact (shield e h 24 (.inr (.inl rfl)) (by decide)).trans f.place
  · exact (shield e h 72 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by decide)).trans f.offset
  · exact (shield e h 56 (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (by decide)).trans f.first
  · exact (shield e h 64 (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by decide)).trans f.total
  · exact (shield e h 80 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (by decide)).trans f.zero80
  · exact (shield e h 88 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (by decide)).trans f.zero88
  · exact (shield e h 96 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (by decide)).trans f.zero96


end Libp2p.OnUnsubscribe.X86_64
