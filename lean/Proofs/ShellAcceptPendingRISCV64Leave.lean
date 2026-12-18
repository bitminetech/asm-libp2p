import Proofs.ShellAcceptPendingRISCV64Memory
namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doLeave (b : Boundary p s base state stop) (live : Live p s base t 65)
    {status : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in10 : t.regs.get? .x10 = some (status))
    (val65 : mappedBytes (p.view t) state.frame 8 = stop)
    (val66 : mappedBytes (p.view t) (state.frame+8#64) 8 = state.saved .x9)
    (val67 : mappedBytes (p.view t) (state.frame+16#64) 8 = state.saved .x18)
    (val68 : mappedBytes (p.view t) (state.frame+24#64) 8 = state.saved .x19)
    (val69 : mappedBytes (p.view t) (state.frame+32#64) 8 = state.saved .x20)
    (val70 : mappedBytes (p.view t) (state.frame+40#64) 8 = state.saved .x21)
    (val71 : mappedBytes (p.view t) (state.frame+48#64) 8 = state.saved .x22)
    : ∃ u, Prefix p base stop state t ([event base 65 (some (state.frame,8)),event base 66 (some ((state.frame+8#64),8)),event base 67 (some ((state.frame+16#64),8)),event base 68 (some ((state.frame+24#64),8)),event base 69 (some ((state.frame+32#64),8)),event base 70 (some ((state.frame+40#64),8)),event base 71 (some ((state.frame+48#64),8)),event base 72,event base 73]) u ∧
      Stable p s u ∧ u.regs.get? .PC = some stop ∧
      u.regs.get? .x1 = some (stop) ∧
      u.regs.get? .x2 = some (state.sp) ∧
      u.regs.get? .x10 = some (status) ∧
      u.regs.get? .x9 = some (state.saved .x9) ∧
      u.regs.get? .x18 = some (state.saved .x18) ∧
      u.regs.get? .x19 = some (state.saved .x19) ∧
      u.regs.get? .x20 = some (state.saved .x20) ∧
      u.regs.get? .x21 = some (state.saved .x21) ∧
      u.regs.get? .x22 = some (state.saved .x22) ∧
      u.mem = t.mem := by
  let m65 := t
  have l65 : Live p s base m65 65 := live
  have r65_2 : m65.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m65,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h65 := field_prefix b l65.stable l65.image 65 l65.pc
    (ptr := state.frame) (address := state.frame) (.Regidx 1) (.Regidx 2) 0 rfl (BitVec.add_zero _)
    (loan := (.wordAt (show Slot state state.frame from by simpa [word] using (scratch b 0 (by decide) (by decide))))) (show Slot state state.frame from by simpa [word] using (scratch b 0 (by decide) (by decide))).aligned
    (fun u regs => reg2 u _ (prep_read r65_2 regs (by decide))) .x1 rfl (by decide) put1
  have v65 : mappedBytes (p.view m65) state.frame 8 = stop := val65
  rw [v65, observe65 _ _ _ r65_2] at h65
  let m66 := writeAdvanced base 65 m65 .x1 (stop)
  have l66 : Live p s base m66 66 := l65.written .x1 _ rfl rfl
  change Prefix p base stop state m65 [event base 65 (some (state.frame,8))] m66 at h65
  have r66_2 : m66.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m66,m65,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h66 := field_prefix b l66.stable l66.image 66 l66.pc
    (ptr := state.frame) (address := (state.frame+8#64)) (.Regidx 9) (.Regidx 2) 8 rfl rfl
    (loan := (.wordAt (scratch b 8 (by decide) (by decide)))) (scratch b 8 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r66_2 regs (by decide))) .x9 rfl (by decide) put9
  have v66 : mappedBytes (p.view m66) (state.frame+8#64) 8 = state.saved .x9 := val66
  rw [v66, observe66 _ _ _ r66_2] at h66
  let m67 := writeAdvanced base 66 m66 .x9 (state.saved .x9)
  have l67 : Live p s base m67 67 := l66.written .x9 _ rfl rfl
  change Prefix p base stop state m66 [event base 66 (some ((state.frame+8#64),8))] m67 at h66
  have r67_2 : m67.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m67,m66,m65,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h67 := field_prefix b l67.stable l67.image 67 l67.pc
    (ptr := state.frame) (address := (state.frame+16#64)) (.Regidx 18) (.Regidx 2) 16 rfl rfl
    (loan := (.wordAt (scratch b 16 (by decide) (by decide)))) (scratch b 16 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r67_2 regs (by decide))) .x18 rfl (by decide) put18
  have v67 : mappedBytes (p.view m67) (state.frame+16#64) 8 = state.saved .x18 := val67
  rw [v67, observe67 _ _ _ r67_2] at h67
  let m68 := writeAdvanced base 67 m67 .x18 (state.saved .x18)
  have l68 : Live p s base m68 68 := l67.written .x18 _ rfl rfl
  change Prefix p base stop state m67 [event base 67 (some ((state.frame+16#64),8))] m68 at h67
  have r68_2 : m68.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m68,m67,m66,m65,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h68 := field_prefix b l68.stable l68.image 68 l68.pc
    (ptr := state.frame) (address := (state.frame+24#64)) (.Regidx 19) (.Regidx 2) 24 rfl rfl
    (loan := (.wordAt (scratch b 24 (by decide) (by decide)))) (scratch b 24 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r68_2 regs (by decide))) .x19 rfl (by decide) put19
  have v68 : mappedBytes (p.view m68) (state.frame+24#64) 8 = state.saved .x19 := val68
  rw [v68, observe68 _ _ _ r68_2] at h68
  let m69 := writeAdvanced base 68 m68 .x19 (state.saved .x19)
  have l69 : Live p s base m69 69 := l68.written .x19 _ rfl rfl
  change Prefix p base stop state m68 [event base 68 (some ((state.frame+24#64),8))] m69 at h68
  have r69_2 : m69.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m69,m68,m67,m66,m65,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h69 := field_prefix b l69.stable l69.image 69 l69.pc
    (ptr := state.frame) (address := (state.frame+32#64)) (.Regidx 20) (.Regidx 2) 32 rfl rfl
    (loan := (.wordAt (scratch b 32 (by decide) (by decide)))) (scratch b 32 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r69_2 regs (by decide))) .x20 rfl (by decide) put20
  have v69 : mappedBytes (p.view m69) (state.frame+32#64) 8 = state.saved .x20 := val69
  rw [v69, observe69 _ _ _ r69_2] at h69
  let m70 := writeAdvanced base 69 m69 .x20 (state.saved .x20)
  have l70 : Live p s base m70 70 := l69.written .x20 _ rfl rfl
  change Prefix p base stop state m69 [event base 69 (some ((state.frame+32#64),8))] m70 at h69
  have r70_2 : m70.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m70,m69,m68,m67,m66,m65,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h70 := field_prefix b l70.stable l70.image 70 l70.pc
    (ptr := state.frame) (address := (state.frame+40#64)) (.Regidx 21) (.Regidx 2) 40 rfl rfl
    (loan := (.wordAt (scratch b 40 (by decide) (by decide)))) (scratch b 40 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r70_2 regs (by decide))) .x21 rfl (by decide) put21
  have v70 : mappedBytes (p.view m70) (state.frame+40#64) 8 = state.saved .x21 := val70
  rw [v70, observe70 _ _ _ r70_2] at h70
  let m71 := writeAdvanced base 70 m70 .x21 (state.saved .x21)
  have l71 : Live p s base m71 71 := l70.written .x21 _ rfl rfl
  change Prefix p base stop state m70 [event base 70 (some ((state.frame+40#64),8))] m71 at h70
  have r71_2 : m71.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m71,m70,m69,m68,m67,m66,m65,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h71 := field_prefix b l71.stable l71.image 71 l71.pc
    (ptr := state.frame) (address := (state.frame+48#64)) (.Regidx 22) (.Regidx 2) 48 rfl rfl
    (loan := (.wordAt (scratch b 48 (by decide) (by decide)))) (scratch b 48 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r71_2 regs (by decide))) .x22 rfl (by decide) put22
  have v71 : mappedBytes (p.view m71) (state.frame+48#64) 8 = state.saved .x22 := val71
  rw [v71, observe71 _ _ _ r71_2] at h71
  let m72 := writeAdvanced base 71 m71 .x22 (state.saved .x22)
  have l72 : Live p s base m72 72 := l71.written .x22 _ rfl rfl
  change Prefix p base stop state m71 [event base 71 (some ((state.frame+48#64),8))] m72 at h71
  have r72_2 : m72.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m72,m71,m70,m69,m68,m67,m66,m65,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h72 := op72 b l72 r72_2
  have back : state.frame + 208#64 = state.sp := by simp [Args.frame,BitVec.sub_add_cancel]
  rw [back] at h72
  let m73 := writeAdvanced base 72 m72 .x2 (state.sp)
  have l73 : Live p s base m73 73 := l72.written .x2 _ rfl rfl
  change Prefix p base stop state m72 [event base 72] m73 at h72
  have r73_1 : m73.regs.get? .x1 = some (stop) := by
    simp (disch := decide) only [m73,m72,m71,m70,m69,m68,m67,m66,m65,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h73 := return_prefix b 73 rfl l73.stable l73.image l73.pc r73_1
  rw [observe_quiet _ _ _ (by decide)] at h73
  let m74 := jumpAdvanced base 73 m73 stop
  have l74 : Stable p s m74 := stable_jump l73.stable
  have r74_1 : m74.regs.get? .x1 = some (stop) := by
    simp (disch := decide) only [m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r74_2 : m74.regs.get? .x2 = some (state.sp) := by
    simp (disch := decide) only [m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r74_10 : m74.regs.get? .x10 = some (status) := by
    simp (disch := decide) only [m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r74_9 : m74.regs.get? .x9 = some (state.saved .x9) := by
    simp (disch := decide) only [m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r74_18 : m74.regs.get? .x18 = some (state.saved .x18) := by
    simp (disch := decide) only [m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r74_19 : m74.regs.get? .x19 = some (state.saved .x19) := by
    simp (disch := decide) only [m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r74_20 : m74.regs.get? .x20 = some (state.saved .x20) := by
    simp (disch := decide) only [m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r74_21 : m74.regs.get? .x21 = some (state.saved .x21) := by
    simp (disch := decide) only [m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r74_22 : m74.regs.get? .x22 = some (state.saved .x22) := by
    simp (disch := decide) only [m74,m73,m72,m71,m70,m69,m68,m67,m66,m65,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  exact ⟨m74,h65.append (h66.append (h67.append (h68.append (h69.append (h70.append (h71.append (h72.append (h73)))))))),l74,read_put _ _ _,r74_1,r74_2,r74_10,r74_9,r74_18,r74_19,r74_20,r74_21,r74_22,rfl⟩

end Libp2p.ShellAcceptPending.RISCV64
