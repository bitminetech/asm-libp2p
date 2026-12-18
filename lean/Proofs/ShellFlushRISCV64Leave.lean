import Proofs.ShellFlushRISCV64Memory
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doLeave (b : Boundary p s base state stop) (live : Live p s base t 71)
    {status : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in10 : t.regs.get? .x10 = some (status))
    (val71 : mappedBytes (p.view t) state.frame 8 = stop)
    (val72 : mappedBytes (p.view t) (state.frame+8#64) 8 = state.saved .x9)
    (val73 : mappedBytes (p.view t) (state.frame+16#64) 8 = state.saved .x18)
    (val74 : mappedBytes (p.view t) (state.frame+24#64) 8 = state.saved .x19)
    (val75 : mappedBytes (p.view t) (state.frame+32#64) 8 = state.saved .x20)
    (val76 : mappedBytes (p.view t) (state.frame+40#64) 8 = state.saved .x21)
    : ∃ u, Prefix p base stop state t ([event base 71 (some (state.frame,8)),event base 72 (some ((state.frame+8#64),8)),event base 73 (some ((state.frame+16#64),8)),event base 74 (some ((state.frame+24#64),8)),event base 75 (some ((state.frame+32#64),8)),event base 76 (some ((state.frame+40#64),8)),event base 77,event base 78]) u ∧
      Stable p s u ∧ u.regs.get? .PC = some stop ∧
      u.regs.get? .x1 = some (stop) ∧
      u.regs.get? .x2 = some (state.sp) ∧
      u.regs.get? .x10 = some (status) ∧
      u.regs.get? .x9 = some (state.saved .x9) ∧
      u.regs.get? .x18 = some (state.saved .x18) ∧
      u.regs.get? .x19 = some (state.saved .x19) ∧
      u.regs.get? .x20 = some (state.saved .x20) ∧
      u.regs.get? .x21 = some (state.saved .x21) ∧
      u.mem = t.mem := by
  let m71 := t
  have l71 : Live p s base m71 71 := live
  have r71_2 : m71.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m71,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h71 := field_prefix b l71.stable l71.image 71 l71.pc
    (ptr := state.frame) (address := state.frame) (.Regidx 1) (.Regidx 2) 0 rfl (BitVec.add_zero _)
    (loan := (.wordAt (show Slot state state.frame from by simpa [word] using (scratch b 0 (by decide) (by decide))))) (show Slot state state.frame from by simpa [word] using (scratch b 0 (by decide) (by decide))).aligned
    (fun u regs => reg2 u _ (prep_read r71_2 regs (by decide))) .x1 rfl (by decide) put1
  have v71 : mappedBytes (p.view m71) state.frame 8 = stop := val71
  rw [v71, observe71 _ _ _ r71_2] at h71
  let m72 := writeAdvanced base 71 m71 .x1 (stop)
  have l72 : Live p s base m72 72 := l71.written .x1 _ rfl rfl
  change Prefix p base stop state m71 [event base 71 (some (state.frame,8))] m72 at h71
  have r72_2 : m72.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m72,m71,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h72 := field_prefix b l72.stable l72.image 72 l72.pc
    (ptr := state.frame) (address := (state.frame+8#64)) (.Regidx 9) (.Regidx 2) 8 rfl rfl
    (loan := (.wordAt (scratch b 8 (by decide) (by decide)))) (scratch b 8 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r72_2 regs (by decide))) .x9 rfl (by decide) put9
  have v72 : mappedBytes (p.view m72) (state.frame+8#64) 8 = state.saved .x9 := val72
  rw [v72, observe72 _ _ _ r72_2] at h72
  let m73 := writeAdvanced base 72 m72 .x9 (state.saved .x9)
  have l73 : Live p s base m73 73 := l72.written .x9 _ rfl rfl
  change Prefix p base stop state m72 [event base 72 (some ((state.frame+8#64),8))] m73 at h72
  have r73_2 : m73.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m73,m72,m71,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h73 := field_prefix b l73.stable l73.image 73 l73.pc
    (ptr := state.frame) (address := (state.frame+16#64)) (.Regidx 18) (.Regidx 2) 16 rfl rfl
    (loan := (.wordAt (scratch b 16 (by decide) (by decide)))) (scratch b 16 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r73_2 regs (by decide))) .x18 rfl (by decide) put18
  have v73 : mappedBytes (p.view m73) (state.frame+16#64) 8 = state.saved .x18 := val73
  rw [v73, observe73 _ _ _ r73_2] at h73
  let m74 := writeAdvanced base 73 m73 .x18 (state.saved .x18)
  have l74 : Live p s base m74 74 := l73.written .x18 _ rfl rfl
  change Prefix p base stop state m73 [event base 73 (some ((state.frame+16#64),8))] m74 at h73
  have r74_2 : m74.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m74,m73,m72,m71,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h74 := field_prefix b l74.stable l74.image 74 l74.pc
    (ptr := state.frame) (address := (state.frame+24#64)) (.Regidx 19) (.Regidx 2) 24 rfl rfl
    (loan := (.wordAt (scratch b 24 (by decide) (by decide)))) (scratch b 24 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r74_2 regs (by decide))) .x19 rfl (by decide) put19
  have v74 : mappedBytes (p.view m74) (state.frame+24#64) 8 = state.saved .x19 := val74
  rw [v74, observe74 _ _ _ r74_2] at h74
  let m75 := writeAdvanced base 74 m74 .x19 (state.saved .x19)
  have l75 : Live p s base m75 75 := l74.written .x19 _ rfl rfl
  change Prefix p base stop state m74 [event base 74 (some ((state.frame+24#64),8))] m75 at h74
  have r75_2 : m75.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m75,m74,m73,m72,m71,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h75 := field_prefix b l75.stable l75.image 75 l75.pc
    (ptr := state.frame) (address := (state.frame+32#64)) (.Regidx 20) (.Regidx 2) 32 rfl rfl
    (loan := (.wordAt (scratch b 32 (by decide) (by decide)))) (scratch b 32 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r75_2 regs (by decide))) .x20 rfl (by decide) put20
  have v75 : mappedBytes (p.view m75) (state.frame+32#64) 8 = state.saved .x20 := val75
  rw [v75, observe75 _ _ _ r75_2] at h75
  let m76 := writeAdvanced base 75 m75 .x20 (state.saved .x20)
  have l76 : Live p s base m76 76 := l75.written .x20 _ rfl rfl
  change Prefix p base stop state m75 [event base 75 (some ((state.frame+32#64),8))] m76 at h75
  have r76_2 : m76.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m76,m75,m74,m73,m72,m71,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h76 := field_prefix b l76.stable l76.image 76 l76.pc
    (ptr := state.frame) (address := (state.frame+40#64)) (.Regidx 21) (.Regidx 2) 40 rfl rfl
    (loan := (.wordAt (scratch b 40 (by decide) (by decide)))) (scratch b 40 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r76_2 regs (by decide))) .x21 rfl (by decide) put21
  have v76 : mappedBytes (p.view m76) (state.frame+40#64) 8 = state.saved .x21 := val76
  rw [v76, observe76 _ _ _ r76_2] at h76
  let m77 := writeAdvanced base 76 m76 .x21 (state.saved .x21)
  have l77 : Live p s base m77 77 := l76.written .x21 _ rfl rfl
  change Prefix p base stop state m76 [event base 76 (some ((state.frame+40#64),8))] m77 at h76
  have r77_2 : m77.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m77,m76,m75,m74,m73,m72,m71,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h77 := op77 b l77 r77_2
  have back : state.frame + 160#64 = state.sp := by simp [Args.frame,BitVec.sub_add_cancel]
  rw [back] at h77
  let m78 := writeAdvanced base 77 m77 .x2 (state.sp)
  have l78 : Live p s base m78 78 := l77.written .x2 _ rfl rfl
  change Prefix p base stop state m77 [event base 77] m78 at h77
  have r78_1 : m78.regs.get? .x1 = some (stop) := by
    simp (disch := decide) only [m78,m77,m76,m75,m74,m73,m72,m71,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h78 := return_prefix b 78 rfl l78.stable l78.image l78.pc r78_1
  rw [observe_quiet _ _ _ (by decide)] at h78
  let m79 := jumpAdvanced base 78 m78 stop
  have l79 : Stable p s m79 := stable_jump l78.stable
  have r79_1 : m79.regs.get? .x1 = some (stop) := by
    simp (disch := decide) only [m79,m78,m77,m76,m75,m74,m73,m72,m71,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r79_2 : m79.regs.get? .x2 = some (state.sp) := by
    simp (disch := decide) only [m79,m78,m77,m76,m75,m74,m73,m72,m71,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r79_10 : m79.regs.get? .x10 = some (status) := by
    simp (disch := decide) only [m79,m78,m77,m76,m75,m74,m73,m72,m71,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r79_9 : m79.regs.get? .x9 = some (state.saved .x9) := by
    simp (disch := decide) only [m79,m78,m77,m76,m75,m74,m73,m72,m71,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r79_18 : m79.regs.get? .x18 = some (state.saved .x18) := by
    simp (disch := decide) only [m79,m78,m77,m76,m75,m74,m73,m72,m71,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r79_19 : m79.regs.get? .x19 = some (state.saved .x19) := by
    simp (disch := decide) only [m79,m78,m77,m76,m75,m74,m73,m72,m71,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r79_20 : m79.regs.get? .x20 = some (state.saved .x20) := by
    simp (disch := decide) only [m79,m78,m77,m76,m75,m74,m73,m72,m71,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r79_21 : m79.regs.get? .x21 = some (state.saved .x21) := by
    simp (disch := decide) only [m79,m78,m77,m76,m75,m74,m73,m72,m71,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  exact ⟨m79,h71.append (h72.append (h73.append (h74.append (h75.append (h76.append (h77.append (h78))))))),l79,read_put _ _ _,r79_1,r79_2,r79_10,r79_9,r79_18,r79_19,r79_20,r79_21,rfl⟩

end Libp2p.ShellFlush.RISCV64
