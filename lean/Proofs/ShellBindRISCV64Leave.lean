import Proofs.ShellBindRISCV64Memory
namespace Libp2p.ShellBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doLeave (b : Boundary p s base state stop) (live : Live p s base t 102)
    {status : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in10 : t.regs.get? .x10 = some (status))
    (val102 : mappedBytes (p.view t) state.frame 8 = stop)
    (val103 : mappedBytes (p.view t) (state.frame+8#64) 8 = state.saved .x9)
    (val104 : mappedBytes (p.view t) (state.frame+16#64) 8 = state.saved .x18)
    (val105 : mappedBytes (p.view t) (state.frame+24#64) 8 = state.saved .x19)
    (val106 : mappedBytes (p.view t) (state.frame+32#64) 8 = state.saved .x20)
    (val107 : mappedBytes (p.view t) (state.frame+40#64) 8 = state.saved .x21)
    (val108 : mappedBytes (p.view t) (state.frame+48#64) 8 = state.saved .x22)
    : ∃ u, Prefix p base stop state t ([event base 102 (some (state.frame,8)),event base 103 (some ((state.frame+8#64),8)),event base 104 (some ((state.frame+16#64),8)),event base 105 (some ((state.frame+24#64),8)),event base 106 (some ((state.frame+32#64),8)),event base 107 (some ((state.frame+40#64),8)),event base 108 (some ((state.frame+48#64),8)),event base 109,event base 110]) u ∧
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
  let m102 := t
  have l102 : Live p s base m102 102 := live
  have r102_2 : m102.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m102,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h102 := field_prefix b l102.stable l102.image 102 l102.pc
    (ptr := state.frame) (address := state.frame) (.Regidx 1) (.Regidx 2) 0 rfl (BitVec.add_zero _)
    (loan := (.wordAt (show Slot state state.frame from by simpa [word] using (scratch b 0 (by decide) (by decide))))) (show Slot state state.frame from by simpa [word] using (scratch b 0 (by decide) (by decide))).aligned
    (fun u regs => reg2 u _ (prep_read r102_2 regs (by decide))) .x1 rfl (by decide) put1
  have v102 : mappedBytes (p.view m102) state.frame 8 = stop := val102
  rw [v102, observe102 _ _ _ r102_2] at h102
  let m103 := writeAdvanced base 102 m102 .x1 (stop)
  have l103 : Live p s base m103 103 := l102.written .x1 _ rfl rfl
  change Prefix p base stop state m102 [event base 102 (some (state.frame,8))] m103 at h102
  have r103_2 : m103.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m103,m102,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h103 := field_prefix b l103.stable l103.image 103 l103.pc
    (ptr := state.frame) (address := (state.frame+8#64)) (.Regidx 9) (.Regidx 2) 8 rfl rfl
    (loan := (.wordAt (scratch b 8 (by decide) (by decide)))) (scratch b 8 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r103_2 regs (by decide))) .x9 rfl (by decide) put9
  have v103 : mappedBytes (p.view m103) (state.frame+8#64) 8 = state.saved .x9 := val103
  rw [v103, observe103 _ _ _ r103_2] at h103
  let m104 := writeAdvanced base 103 m103 .x9 (state.saved .x9)
  have l104 : Live p s base m104 104 := l103.written .x9 _ rfl rfl
  change Prefix p base stop state m103 [event base 103 (some ((state.frame+8#64),8))] m104 at h103
  have r104_2 : m104.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m104,m103,m102,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h104 := field_prefix b l104.stable l104.image 104 l104.pc
    (ptr := state.frame) (address := (state.frame+16#64)) (.Regidx 18) (.Regidx 2) 16 rfl rfl
    (loan := (.wordAt (scratch b 16 (by decide) (by decide)))) (scratch b 16 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r104_2 regs (by decide))) .x18 rfl (by decide) put18
  have v104 : mappedBytes (p.view m104) (state.frame+16#64) 8 = state.saved .x18 := val104
  rw [v104, observe104 _ _ _ r104_2] at h104
  let m105 := writeAdvanced base 104 m104 .x18 (state.saved .x18)
  have l105 : Live p s base m105 105 := l104.written .x18 _ rfl rfl
  change Prefix p base stop state m104 [event base 104 (some ((state.frame+16#64),8))] m105 at h104
  have r105_2 : m105.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m105,m104,m103,m102,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h105 := field_prefix b l105.stable l105.image 105 l105.pc
    (ptr := state.frame) (address := (state.frame+24#64)) (.Regidx 19) (.Regidx 2) 24 rfl rfl
    (loan := (.wordAt (scratch b 24 (by decide) (by decide)))) (scratch b 24 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r105_2 regs (by decide))) .x19 rfl (by decide) put19
  have v105 : mappedBytes (p.view m105) (state.frame+24#64) 8 = state.saved .x19 := val105
  rw [v105, observe105 _ _ _ r105_2] at h105
  let m106 := writeAdvanced base 105 m105 .x19 (state.saved .x19)
  have l106 : Live p s base m106 106 := l105.written .x19 _ rfl rfl
  change Prefix p base stop state m105 [event base 105 (some ((state.frame+24#64),8))] m106 at h105
  have r106_2 : m106.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m106,m105,m104,m103,m102,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h106 := field_prefix b l106.stable l106.image 106 l106.pc
    (ptr := state.frame) (address := (state.frame+32#64)) (.Regidx 20) (.Regidx 2) 32 rfl rfl
    (loan := (.wordAt (scratch b 32 (by decide) (by decide)))) (scratch b 32 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r106_2 regs (by decide))) .x20 rfl (by decide) put20
  have v106 : mappedBytes (p.view m106) (state.frame+32#64) 8 = state.saved .x20 := val106
  rw [v106, observe106 _ _ _ r106_2] at h106
  let m107 := writeAdvanced base 106 m106 .x20 (state.saved .x20)
  have l107 : Live p s base m107 107 := l106.written .x20 _ rfl rfl
  change Prefix p base stop state m106 [event base 106 (some ((state.frame+32#64),8))] m107 at h106
  have r107_2 : m107.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m107,m106,m105,m104,m103,m102,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h107 := field_prefix b l107.stable l107.image 107 l107.pc
    (ptr := state.frame) (address := (state.frame+40#64)) (.Regidx 21) (.Regidx 2) 40 rfl rfl
    (loan := (.wordAt (scratch b 40 (by decide) (by decide)))) (scratch b 40 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r107_2 regs (by decide))) .x21 rfl (by decide) put21
  have v107 : mappedBytes (p.view m107) (state.frame+40#64) 8 = state.saved .x21 := val107
  rw [v107, observe107 _ _ _ r107_2] at h107
  let m108 := writeAdvanced base 107 m107 .x21 (state.saved .x21)
  have l108 : Live p s base m108 108 := l107.written .x21 _ rfl rfl
  change Prefix p base stop state m107 [event base 107 (some ((state.frame+40#64),8))] m108 at h107
  have r108_2 : m108.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m108,m107,m106,m105,m104,m103,m102,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h108 := field_prefix b l108.stable l108.image 108 l108.pc
    (ptr := state.frame) (address := (state.frame+48#64)) (.Regidx 22) (.Regidx 2) 48 rfl rfl
    (loan := (.wordAt (scratch b 48 (by decide) (by decide)))) (scratch b 48 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r108_2 regs (by decide))) .x22 rfl (by decide) put22
  have v108 : mappedBytes (p.view m108) (state.frame+48#64) 8 = state.saved .x22 := val108
  rw [v108, observe108 _ _ _ r108_2] at h108
  let m109 := writeAdvanced base 108 m108 .x22 (state.saved .x22)
  have l109 : Live p s base m109 109 := l108.written .x22 _ rfl rfl
  change Prefix p base stop state m108 [event base 108 (some ((state.frame+48#64),8))] m109 at h108
  have r109_2 : m109.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m109,m108,m107,m106,m105,m104,m103,m102,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h109 := op109 b l109 r109_2
  have back : state.frame + 208#64 = state.sp := by simp [Args.frame,BitVec.sub_add_cancel]
  rw [back] at h109
  let m110 := writeAdvanced base 109 m109 .x2 (state.sp)
  have l110 : Live p s base m110 110 := l109.written .x2 _ rfl rfl
  change Prefix p base stop state m109 [event base 109] m110 at h109
  have r110_1 : m110.regs.get? .x1 = some (stop) := by
    simp (disch := decide) only [m110,m109,m108,m107,m106,m105,m104,m103,m102,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h110 := return_prefix b 110 rfl l110.stable l110.image l110.pc r110_1
  rw [observe_quiet _ _ _ (by decide)] at h110
  let m111 := jumpAdvanced base 110 m110 stop
  have l111 : Stable p s m111 := stable_jump l110.stable
  have r111_1 : m111.regs.get? .x1 = some (stop) := by
    simp (disch := decide) only [m111,m110,m109,m108,m107,m106,m105,m104,m103,m102,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r111_2 : m111.regs.get? .x2 = some (state.sp) := by
    simp (disch := decide) only [m111,m110,m109,m108,m107,m106,m105,m104,m103,m102,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r111_10 : m111.regs.get? .x10 = some (status) := by
    simp (disch := decide) only [m111,m110,m109,m108,m107,m106,m105,m104,m103,m102,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r111_9 : m111.regs.get? .x9 = some (state.saved .x9) := by
    simp (disch := decide) only [m111,m110,m109,m108,m107,m106,m105,m104,m103,m102,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r111_18 : m111.regs.get? .x18 = some (state.saved .x18) := by
    simp (disch := decide) only [m111,m110,m109,m108,m107,m106,m105,m104,m103,m102,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r111_19 : m111.regs.get? .x19 = some (state.saved .x19) := by
    simp (disch := decide) only [m111,m110,m109,m108,m107,m106,m105,m104,m103,m102,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r111_20 : m111.regs.get? .x20 = some (state.saved .x20) := by
    simp (disch := decide) only [m111,m110,m109,m108,m107,m106,m105,m104,m103,m102,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r111_21 : m111.regs.get? .x21 = some (state.saved .x21) := by
    simp (disch := decide) only [m111,m110,m109,m108,m107,m106,m105,m104,m103,m102,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r111_22 : m111.regs.get? .x22 = some (state.saved .x22) := by
    simp (disch := decide) only [m111,m110,m109,m108,m107,m106,m105,m104,m103,m102,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  exact ⟨m111,h102.append (h103.append (h104.append (h105.append (h106.append (h107.append (h108.append (h109.append (h110)))))))),l111,read_put _ _ _,r111_1,r111_2,r111_10,r111_9,r111_18,r111_19,r111_20,r111_21,r111_22,rfl⟩

end Libp2p.ShellBind.RISCV64
