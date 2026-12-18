import Proofs.ShellAcceptPendingRISCV64Memory
namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doPublish (b : Boundary p s base state stop) (live : Live p s base t 61)
    {q : Request}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in19 : t.regs.get? .x19 = some (state.request.listener))
    (in6 : t.regs.get? .x6 = some (56#64))
    (val61 : mappedBytes (p.view t) (state.events+16#64) 8 = word q.count)
    : ∃ u, Prefix p base stop state t ([event base 61 (some ((state.events+16#64),8)),event base 62,event base 63 (some ((state.events+16#64),8))]) u ∧
      Live p s base u 64 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x19 = some (state.request.listener) ∧
      u.mem = (store p t (state.events+16#64) ((word q.count + 56#64))).mem := by
  let m61 := t
  have l61 : Live p s base m61 61 := live
  have r61_18 : m61.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m61,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in6]
  have h61 := field_prefix b l61.stable l61.image 61 l61.pc
    (ptr := state.events) (address := (state.events+16#64)) (.Regidx 7) (.Regidx 18) 16 rfl rfl
    (loan := (.wordAt (listSlot b 16 (by decide) (by decide)))) (listSlot b 16 (by decide) (by decide)).aligned
    (fun u regs => reg18 u _ (prep_read r61_18 regs (by decide))) .x7 rfl (by decide) put7
  have v61 : mappedBytes (p.view m61) (state.events+16#64) 8 = word q.count := val61
  rw [v61, observe61 _ _ _ r61_18] at h61
  let m62 := writeAdvanced base 61 m61 .x7 (word q.count)
  have l62 : Live p s base m62 62 := l61.written .x7 _ rfl rfl
  change Prefix p base stop state m61 [event base 61 (some ((state.events+16#64),8))] m62 at h61
  have r62_7 : m62.regs.get? .x7 = some (word q.count) := by
    simp (disch := decide) only [m62,m61,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in6]
  have r62_6 : m62.regs.get? .x6 = some (56#64) := by
    simp (disch := decide) only [m62,m61,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in6]
  have h62 := op62 b l62 r62_7 r62_6
  let m63 := writeAdvanced base 62 m62 .x7 ((word q.count + 56#64))
  have l63 : Live p s base m63 63 := l62.written .x7 _ rfl rfl
  change Prefix p base stop state m62 [event base 62] m63 at h62
  have r63_18 : m63.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m63,m62,m61,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in6]
  have r63_7 : m63.regs.get? .x7 = some ((word q.count + 56#64)) := by
    simp (disch := decide) only [m63,m62,m61,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in6]
  have slot63 : Slot state (state.events+16#64) := (listSlot b 16 (by decide) (by decide))
  have h63 := store_prefix b slot63 63 l63 (word := (word q.count + 56#64)) (ptr := state.events)
    (.Regidx 7) (.Regidx 18) 16 rfl rfl
    (fun u regs => reg18 u _ (prep_read r63_18 regs (by decide)))
    (fun u regs => reg7 u _ (prep_read r63_7 regs (by decide)))
  rw [observe63 _ _ _ r63_18] at h63
  let m64 := stored 63 base (p.physical (state.events+16#64)) ((word q.count + 56#64)) m63
  have l64 : Live p s base m64 64 := l63.stored_next b slot63 _ rfl
  have mem63 := stored_memory (p:=p) (t:=m63) 63 base (state.events+16#64) ((word q.count + 56#64)) (show m63.mem = t.mem from rfl)
  have r64_2 : m64.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m64,m63,m62,m61,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in6]
  have r64_9 : m64.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m64,m63,m62,m61,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in6]
  have r64_18 : m64.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m64,m63,m62,m61,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in6]
  have r64_19 : m64.regs.get? .x19 = some (state.request.listener) := by
    simp (disch := decide) only [m64,m63,m62,m61,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in6]
  exact ⟨m64,h61.append (h62.append (h63)),l64,r64_2,r64_9,r64_18,r64_19,mem63⟩

end Libp2p.ShellAcceptPending.RISCV64
