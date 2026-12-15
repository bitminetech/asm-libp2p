import Proofs.AllocSlotRISCV64Loop

namespace Libp2p.AllocSlot.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
set_option linter.unusedSimpArgs false
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
theorem call {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) :
    ∃ final, ClosedExecution base stop (PeerSafe p base state query out stop q)
      s (publicTrace base state query out q) final ∧ Stable p s final ∧
      final.regs.get? .x10 = some 0#64 ∧ final.mem = (expected p s query out q).mem := by
  have l0 : Live p s base s 0 := ⟨Stable.refl p s,b.image,by simpa [sitePC,siteAt,sites] using b.pc⟩
  have ptr0 : s.regs.get? .x10 = some state := by exact b.statePointer
  have loan0 : Borrowed q state query state 8 := by
    simpa using Borrowed.field (q := q) (state := state) (query := query) 0 rfl (by decide)
  have h0 := field_prefix b l0.stable l0.image 0 l0.pc
    (ptr := state) (address := state) (.Regidx 13) (.Regidx 10) 0 rfl (BitVec.add_zero _)
    loan0 (b.aligned _ loan0) (fun u regs => reg10 u _ (prep_read ptr0 regs (by decide)))
    .x13 rfl (by decide) put13
  have field0 : mappedBytes (p.view s) state 8 = BitVec.ofNat 64 q.offset := b.fields.1
  rw [field0,observe0 _ _ _ ptr0] at h0
  let m1 := writeAdvanced base 0 s .x13 (BitVec.ofNat 64 q.offset)
  have l1 : Live p s base m1 1 := l0.written .x13 _ rfl rfl
  have ptr1 : m1.regs.get? .x10 = some state := by simp (disch := decide) only [m1,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put,b.statePointer]
  have loan1 : Borrowed q state query (state+8) 8 := by
    exact .field 8 rfl (by decide)
  have h1 := field_prefix b l1.stable l1.image 1 l1.pc
    (ptr := state) (address := (state+8)) (.Regidx 14) (.Regidx 10) 8 rfl rfl
    loan1 (b.aligned _ loan1) (fun u regs => reg10 u _ (prep_read ptr1 regs (by decide)))
    .x14 rfl (by decide) put14
  have field1 : mappedBytes (p.view m1) (state+8) 8 = BitVec.ofNat 64 q.heads.length := b.fields.2.1
  rw [field1,observe1 _ _ _ ptr1] at h1
  let m2 := writeAdvanced base 1 m1 .x14 (BitVec.ofNat 64 q.heads.length)
  have l2 : Live p s base m2 2 := l1.written .x14 _ rfl rfl
  have ptr2 : m2.regs.get? .x10 = some state := by simp (disch := decide) only [m2,m1,jumpAdvanced,fallthrough,writeAdvanced,finishAt,prepared,stored,patch_regs,read_put_other,read_put,b.statePointer]
  have loan2 : Borrowed q state query (state+16) 8 := by
    exact .field 16 rfl (by decide)
  have h2 := field_prefix b l2.stable l2.image 2 l2.pc
    (ptr := state) (address := (state+16)) (.Regidx 15) (.Regidx 10) 16 rfl rfl
    loan2 (b.aligned _ loan2) (fun u regs => reg10 u _ (prep_read ptr2 regs (by decide)))
    .x15 rfl (by decide) put15
  have field2 : mappedBytes (p.view m2) (state+16) 8 = BitVec.ofNat 64 (stride q) := b.fields.2.2
  rw [field2,observe2 _ _ _ ptr2] at h2
  let m3 := writeAdvanced base 2 m2 .x15 (BitVec.ofNat 64 (stride q))
  have l3 : Live p s base m3 3 := l2.written .x15 _ rfl rfl
  have inv : Invariant q m3 query out (BitVec.ofNat 64 q.offset) q.heads.length := by
    constructor <;> simp (disch := decide) only [m3,m2,m1,writeAdvanced,finishAt,prepared,read_put_other,read_put,b.queryPointer,b.resultPointer]
  obtain ⟨f,run,stable,status,mem⟩ := scan_table b q.heads l3 inv rfl 0 (first _).symm
    (Nat.zero_add _) b.table
  exact ⟨f,(h0 _ _ (h1 _ _ (h2 _ _ run))),stable,status,mem⟩

end Libp2p.AllocSlot.RISCV64
