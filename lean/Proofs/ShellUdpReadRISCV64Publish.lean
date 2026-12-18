import Proofs.ShellUdpReadRISCV64Memory
namespace Libp2p.ShellUdpRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doPublish (b : Boundary p s base state stop) (live : Live p s base t 52)
    {q : Request} {n : Nat}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in9 : t.regs.get? .x9 = some (state.ctx))
    (in18 : t.regs.get? .x18 = some (state.events))
    (in19 : t.regs.get? .x19 = some (word state.request.index))
    (in20 : t.regs.get? .x20 = some (state.request.socket))
    (in6 : t.regs.get? .x6 = some (word (size n)))
    (val52 : mappedBytes (p.view t) (state.events+16#64) 8 = word q.count)
    : ∃ u, Prefix p base stop state t ([event base 52 (some ((state.events+16#64),8)),event base 53,event base 54 (some ((state.events+16#64),8)),event base 55]) u ∧
      Live p s base u 15 ∧
      u.regs.get? .x2 = some (state.frame) ∧
      u.regs.get? .x9 = some (state.ctx) ∧
      u.regs.get? .x18 = some (state.events) ∧
      u.regs.get? .x19 = some (word state.request.index) ∧
      u.regs.get? .x20 = some (state.request.socket) ∧
      u.mem = (store p t (state.events+16#64) ((word q.count + word (size n)))).mem := by
  let m52 := t
  have l52 : Live p s base m52 52 := live
  have r52_18 : m52.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m52,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6]
  have h52 := field_prefix b l52.stable l52.image 52 l52.pc
    (ptr := state.events) (address := (state.events+16#64)) (.Regidx 7) (.Regidx 18) 16 rfl rfl
    (loan := (.wordAt (listSlot b 16 (by decide) (by decide)))) (listSlot b 16 (by decide) (by decide)).aligned
    (fun u regs => reg18 u _ (prep_read r52_18 regs (by decide))) .x7 rfl (by decide) put7
  have v52 : mappedBytes (p.view m52) (state.events+16#64) 8 = word q.count := val52
  rw [v52, observe52 _ _ _ r52_18] at h52
  let m53 := writeAdvanced base 52 m52 .x7 (word q.count)
  have l53 : Live p s base m53 53 := l52.written .x7 _ rfl rfl
  change Prefix p base stop state m52 [event base 52 (some ((state.events+16#64),8))] m53 at h52
  have r53_7 : m53.regs.get? .x7 = some (word q.count) := by
    simp (disch := decide) only [m53,m52,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6]
  have r53_6 : m53.regs.get? .x6 = some (word (size n)) := by
    simp (disch := decide) only [m53,m52,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6]
  have h53 := op53 b l53 r53_7 r53_6
  let m54 := writeAdvanced base 53 m53 .x7 ((word q.count + word (size n)))
  have l54 : Live p s base m54 54 := l53.written .x7 _ rfl rfl
  change Prefix p base stop state m53 [event base 53] m54 at h53
  have r54_18 : m54.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m54,m53,m52,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6]
  have r54_7 : m54.regs.get? .x7 = some ((word q.count + word (size n))) := by
    simp (disch := decide) only [m54,m53,m52,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6]
  have slot54 : Slot state (state.events+16#64) := (listSlot b 16 (by decide) (by decide))
  have h54 := store_prefix b slot54 54 l54 (word := (word q.count + word (size n))) (ptr := state.events)
    (.Regidx 7) (.Regidx 18) 16 rfl rfl
    (fun u regs => reg18 u _ (prep_read r54_18 regs (by decide)))
    (fun u regs => reg7 u _ (prep_read r54_7 regs (by decide)))
  rw [observe54 _ _ _ r54_18] at h54
  let m55 := stored 54 base (p.physical (state.events+16#64)) ((word q.count + word (size n))) m54
  have l55 : Live p s base m55 55 := l54.stored_next b slot54 _ rfl
  have mem54 := stored_memory (p:=p) (t:=m54) 54 base (state.events+16#64) ((word q.count + word (size n))) (show m54.mem = t.mem from rfl)
  have h55 := branch55 b l55
  let m56 := jumpAdvanced base 55 m55 (sitePC base 15)
  have l56 : Live p s base m56 15 := l55.jumped
  have r56_2 : m56.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m56,m55,m54,m53,m52,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6]
  have r56_9 : m56.regs.get? .x9 = some (state.ctx) := by
    simp (disch := decide) only [m56,m55,m54,m53,m52,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6]
  have r56_18 : m56.regs.get? .x18 = some (state.events) := by
    simp (disch := decide) only [m56,m55,m54,m53,m52,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6]
  have r56_19 : m56.regs.get? .x19 = some (word state.request.index) := by
    simp (disch := decide) only [m56,m55,m54,m53,m52,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6]
  have r56_20 : m56.regs.get? .x20 = some (state.request.socket) := by
    simp (disch := decide) only [m56,m55,m54,m53,m52,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in9,in18,in19,in20,in6]
  exact ⟨m56,h52.append (h53.append (h54.append (h55))),l56,r56_2,r56_9,r56_18,r56_19,r56_20,mem54⟩

end Libp2p.ShellUdpRead.RISCV64
