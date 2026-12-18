import Proofs.ShellListenRISCV64Memory
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doLeave (b : Boundary p s base state stop) (live : Live p s base t 96)
    {status : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in10 : t.regs.get? .x10 = some (status))
    (val96 : mappedBytes (p.view t) state.frame 8 = stop)
    (val97 : mappedBytes (p.view t) (state.frame+8#64) 8 = state.saved .x9)
    (val98 : mappedBytes (p.view t) (state.frame+16#64) 8 = state.saved .x18)
    (val99 : mappedBytes (p.view t) (state.frame+24#64) 8 = state.saved .x19)
    (val100 : mappedBytes (p.view t) (state.frame+32#64) 8 = state.saved .x20)
    (val101 : mappedBytes (p.view t) (state.frame+40#64) 8 = state.saved .x21)
    (val102 : mappedBytes (p.view t) (state.frame+48#64) 8 = state.saved .x22)
    : ∃ u, Prefix p base stop state t ([event base 96 (some (state.frame,8)),event base 97 (some ((state.frame+8#64),8)),event base 98 (some ((state.frame+16#64),8)),event base 99 (some ((state.frame+24#64),8)),event base 100 (some ((state.frame+32#64),8)),event base 101 (some ((state.frame+40#64),8)),event base 102 (some ((state.frame+48#64),8)),event base 103,event base 104]) u ∧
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
  let m96 := t
  have l96 : Live p s base m96 96 := live
  have r96_2 : m96.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m96,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h96 := field_prefix b l96.stable l96.image 96 l96.pc
    (ptr := state.frame) (address := state.frame) (.Regidx 1) (.Regidx 2) 0 rfl (BitVec.add_zero _)
    (loan := (.wordAt (show Slot state state.frame from by simpa [word] using (scratch b 0 (by decide) (by decide))))) (show Slot state state.frame from by simpa [word] using (scratch b 0 (by decide) (by decide))).aligned
    (fun u regs => reg2 u _ (prep_read r96_2 regs (by decide))) .x1 rfl (by decide) put1
  have v96 : mappedBytes (p.view m96) state.frame 8 = stop := val96
  rw [v96, observe96 _ _ _ r96_2] at h96
  let m97 := writeAdvanced base 96 m96 .x1 (stop)
  have l97 : Live p s base m97 97 := l96.written .x1 _ rfl rfl
  change Prefix p base stop state m96 [event base 96 (some (state.frame,8))] m97 at h96
  have r97_2 : m97.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m97,m96,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h97 := field_prefix b l97.stable l97.image 97 l97.pc
    (ptr := state.frame) (address := (state.frame+8#64)) (.Regidx 9) (.Regidx 2) 8 rfl rfl
    (loan := (.wordAt (scratch b 8 (by decide) (by decide)))) (scratch b 8 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r97_2 regs (by decide))) .x9 rfl (by decide) put9
  have v97 : mappedBytes (p.view m97) (state.frame+8#64) 8 = state.saved .x9 := val97
  rw [v97, observe97 _ _ _ r97_2] at h97
  let m98 := writeAdvanced base 97 m97 .x9 (state.saved .x9)
  have l98 : Live p s base m98 98 := l97.written .x9 _ rfl rfl
  change Prefix p base stop state m97 [event base 97 (some ((state.frame+8#64),8))] m98 at h97
  have r98_2 : m98.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m98,m97,m96,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h98 := field_prefix b l98.stable l98.image 98 l98.pc
    (ptr := state.frame) (address := (state.frame+16#64)) (.Regidx 18) (.Regidx 2) 16 rfl rfl
    (loan := (.wordAt (scratch b 16 (by decide) (by decide)))) (scratch b 16 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r98_2 regs (by decide))) .x18 rfl (by decide) put18
  have v98 : mappedBytes (p.view m98) (state.frame+16#64) 8 = state.saved .x18 := val98
  rw [v98, observe98 _ _ _ r98_2] at h98
  let m99 := writeAdvanced base 98 m98 .x18 (state.saved .x18)
  have l99 : Live p s base m99 99 := l98.written .x18 _ rfl rfl
  change Prefix p base stop state m98 [event base 98 (some ((state.frame+16#64),8))] m99 at h98
  have r99_2 : m99.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m99,m98,m97,m96,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h99 := field_prefix b l99.stable l99.image 99 l99.pc
    (ptr := state.frame) (address := (state.frame+24#64)) (.Regidx 19) (.Regidx 2) 24 rfl rfl
    (loan := (.wordAt (scratch b 24 (by decide) (by decide)))) (scratch b 24 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r99_2 regs (by decide))) .x19 rfl (by decide) put19
  have v99 : mappedBytes (p.view m99) (state.frame+24#64) 8 = state.saved .x19 := val99
  rw [v99, observe99 _ _ _ r99_2] at h99
  let m100 := writeAdvanced base 99 m99 .x19 (state.saved .x19)
  have l100 : Live p s base m100 100 := l99.written .x19 _ rfl rfl
  change Prefix p base stop state m99 [event base 99 (some ((state.frame+24#64),8))] m100 at h99
  have r100_2 : m100.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m100,m99,m98,m97,m96,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h100 := field_prefix b l100.stable l100.image 100 l100.pc
    (ptr := state.frame) (address := (state.frame+32#64)) (.Regidx 20) (.Regidx 2) 32 rfl rfl
    (loan := (.wordAt (scratch b 32 (by decide) (by decide)))) (scratch b 32 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r100_2 regs (by decide))) .x20 rfl (by decide) put20
  have v100 : mappedBytes (p.view m100) (state.frame+32#64) 8 = state.saved .x20 := val100
  rw [v100, observe100 _ _ _ r100_2] at h100
  let m101 := writeAdvanced base 100 m100 .x20 (state.saved .x20)
  have l101 : Live p s base m101 101 := l100.written .x20 _ rfl rfl
  change Prefix p base stop state m100 [event base 100 (some ((state.frame+32#64),8))] m101 at h100
  have r101_2 : m101.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m101,m100,m99,m98,m97,m96,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h101 := field_prefix b l101.stable l101.image 101 l101.pc
    (ptr := state.frame) (address := (state.frame+40#64)) (.Regidx 21) (.Regidx 2) 40 rfl rfl
    (loan := (.wordAt (scratch b 40 (by decide) (by decide)))) (scratch b 40 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r101_2 regs (by decide))) .x21 rfl (by decide) put21
  have v101 : mappedBytes (p.view m101) (state.frame+40#64) 8 = state.saved .x21 := val101
  rw [v101, observe101 _ _ _ r101_2] at h101
  let m102 := writeAdvanced base 101 m101 .x21 (state.saved .x21)
  have l102 : Live p s base m102 102 := l101.written .x21 _ rfl rfl
  change Prefix p base stop state m101 [event base 101 (some ((state.frame+40#64),8))] m102 at h101
  have r102_2 : m102.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m102,m101,m100,m99,m98,m97,m96,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h102 := field_prefix b l102.stable l102.image 102 l102.pc
    (ptr := state.frame) (address := (state.frame+48#64)) (.Regidx 22) (.Regidx 2) 48 rfl rfl
    (loan := (.wordAt (scratch b 48 (by decide) (by decide)))) (scratch b 48 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r102_2 regs (by decide))) .x22 rfl (by decide) put22
  have v102 : mappedBytes (p.view m102) (state.frame+48#64) 8 = state.saved .x22 := val102
  rw [v102, observe102 _ _ _ r102_2] at h102
  let m103 := writeAdvanced base 102 m102 .x22 (state.saved .x22)
  have l103 : Live p s base m103 103 := l102.written .x22 _ rfl rfl
  change Prefix p base stop state m102 [event base 102 (some ((state.frame+48#64),8))] m103 at h102
  have r103_2 : m103.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m103,m102,m101,m100,m99,m98,m97,m96,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h103 := op103 b l103 r103_2
  have back : state.frame + 208#64 = state.sp := by simp [Args.frame,BitVec.sub_add_cancel]
  rw [back] at h103
  let m104 := writeAdvanced base 103 m103 .x2 (state.sp)
  have l104 : Live p s base m104 104 := l103.written .x2 _ rfl rfl
  change Prefix p base stop state m103 [event base 103] m104 at h103
  have r104_1 : m104.regs.get? .x1 = some (stop) := by
    simp (disch := decide) only [m104,m103,m102,m101,m100,m99,m98,m97,m96,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h104 := return_prefix b 104 rfl l104.stable l104.image l104.pc r104_1
  rw [observe_quiet _ _ _ (by decide)] at h104
  let m105 := jumpAdvanced base 104 m104 stop
  have l105 : Stable p s m105 := stable_jump l104.stable
  have r105_1 : m105.regs.get? .x1 = some (stop) := by
    simp (disch := decide) only [m105,m104,m103,m102,m101,m100,m99,m98,m97,m96,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r105_2 : m105.regs.get? .x2 = some (state.sp) := by
    simp (disch := decide) only [m105,m104,m103,m102,m101,m100,m99,m98,m97,m96,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r105_10 : m105.regs.get? .x10 = some (status) := by
    simp (disch := decide) only [m105,m104,m103,m102,m101,m100,m99,m98,m97,m96,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r105_9 : m105.regs.get? .x9 = some (state.saved .x9) := by
    simp (disch := decide) only [m105,m104,m103,m102,m101,m100,m99,m98,m97,m96,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r105_18 : m105.regs.get? .x18 = some (state.saved .x18) := by
    simp (disch := decide) only [m105,m104,m103,m102,m101,m100,m99,m98,m97,m96,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r105_19 : m105.regs.get? .x19 = some (state.saved .x19) := by
    simp (disch := decide) only [m105,m104,m103,m102,m101,m100,m99,m98,m97,m96,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r105_20 : m105.regs.get? .x20 = some (state.saved .x20) := by
    simp (disch := decide) only [m105,m104,m103,m102,m101,m100,m99,m98,m97,m96,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r105_21 : m105.regs.get? .x21 = some (state.saved .x21) := by
    simp (disch := decide) only [m105,m104,m103,m102,m101,m100,m99,m98,m97,m96,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r105_22 : m105.regs.get? .x22 = some (state.saved .x22) := by
    simp (disch := decide) only [m105,m104,m103,m102,m101,m100,m99,m98,m97,m96,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  exact ⟨m105,h96.append (h97.append (h98.append (h99.append (h100.append (h101.append (h102.append (h103.append (h104)))))))),l105,read_put _ _ _,r105_1,r105_2,r105_10,r105_9,r105_18,r105_19,r105_20,r105_21,r105_22,rfl⟩

end Libp2p.ShellListen.RISCV64
