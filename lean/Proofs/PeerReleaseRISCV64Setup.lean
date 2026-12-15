import Proofs.PeerReleaseRISCV64State
import Proofs.PeerReleaseRISCV64Loop
namespace Libp2p.PeerRelease.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

theorem setup {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) :
    ∃ t, Prefix p base stop state query out q s (headerTrace base state out) t ∧
      Live p s base t 3 ∧ Invariant t query q 0 ∧ t.mem = (setState p s (out + 4) 0).mem := by
  let m0 := s
  have l0 : Live p s base m0 0 :=
    ⟨Stable.refl p s, b.image, by simpa [m0, sitePC, siteAt, sites] using b.pc⟩
  have ptr0 : m0.regs.get? .x10 = some state := by
    simp (disch := decide) only [m0,
      writeAdvanced, finishAt, prepared, read_put, read_put_other, b.statePointer, b.queryPointer]
  let m1 := writeAdvanced base 0 m0 .x13 (BitVec.ofNat 64 q.count)
  have l1 : Live p s base m1 1 := l0.written .x13 _ rfl rfl
  have h0 := field_prefix b l0.stable l0.image 0 l0.pc
    (ptr := state) (address := state) (.Regidx 13) (.Regidx 10) 0 rfl (BitVec.add_zero _)
    (loan := Borrowed.count) b.stateAligned
    (fun u regs => reg10 u _ (prep_read ptr0 regs (by decide))) .x13 rfl (by decide) put13
  have value0 : mappedBytes (p.view m0) (state) 8 = BitVec.ofNat 64 q.count := b.countWord
  rw [value0, observe0 _ _ _ ptr0] at h0
  have ptr1 : m1.regs.get? .x12 = some out := by
    simp (disch := decide) only [m1,m0,writeAdvanced,finishAt,prepared,read_put_other,b.outPointer]
  have h1 := state_prefix b l1.stable l1.image l1.pc ptr1
  rw [observe1 _ _ _ ptr1] at h1
  let m2 := storedState base (p.physical (out + 4)) 0 m1
  have l2 : Live p s base m2 2 := by
    have ready := l1.stable.put .nextPC (sequentialTarget base 1) rfl
    have code : ImageMapped (p.view (prepared base 1 m1)) base := l1.image
    refine ⟨(stable_state b ready 0).put .PC _ rfl, state_image b code 0, ?_⟩
    unfold m2
    rw [storedState, read_put, sequentialTarget, sitePC, sitePC, BitVec.add_assoc,
      ← BitVec.ofNat_add]
    rfl
  have h2 := constant_prefix b l2.stable l2.image 2 l2.pc (.Regidx 12) .x12
    (by decide) rfl 0 rfl put12
  rw [observe_quiet _ _ _ (by decide)] at h2
  have regs (t : Machine) (p : Address) (v : BitVec 32) :
      (MuxRst.RISCV64.patchU32 t p v).regs = t.regs := rfl
  refine ⟨_, h0.append (h1.append h2), l2.written .x12 _ rfl rfl, ?_, rfl⟩
  constructor <;> simp (disch := decide) only [m2,m1,m0,storedState,regs,writeAdvanced,
    finishAt,prepared,read_put,read_put_other,cell_zero,b.queryPointer] <;> rfl

end Libp2p.PeerRelease.RISCV64
