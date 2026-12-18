import Proofs.ShellUdpReadRISCV64Memory
namespace Libp2p.ShellUdpRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}



theorem doLeave (b : Boundary p s base state stop) (live : Live p s base t 57)
    {status : Address}
    (in2 : t.regs.get? .x2 = some (state.frame))
    (in10 : t.regs.get? .x10 = some (status))
    (val57 : mappedBytes (p.view t) state.frame 8 = stop)
    (val58 : mappedBytes (p.view t) (state.frame+8#64) 8 = state.saved .x9)
    (val59 : mappedBytes (p.view t) (state.frame+16#64) 8 = state.saved .x18)
    (val60 : mappedBytes (p.view t) (state.frame+24#64) 8 = state.saved .x19)
    (val61 : mappedBytes (p.view t) (state.frame+32#64) 8 = state.saved .x20)
    (val62 : mappedBytes (p.view t) (state.frame+40#64) 8 = state.saved .x21)
    (val63 : mappedBytes (p.view t) (state.frame+48#64) 8 = state.saved .x22)
    : ∃ u, Prefix p base stop state t ([event base 57 (some (state.frame,8)),event base 58 (some ((state.frame+8#64),8)),event base 59 (some ((state.frame+16#64),8)),event base 60 (some ((state.frame+24#64),8)),event base 61 (some ((state.frame+32#64),8)),event base 62 (some ((state.frame+40#64),8)),event base 63 (some ((state.frame+48#64),8)),event base 64,event base 65]) u ∧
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
  let m57 := t
  have l57 : Live p s base m57 57 := live
  have r57_2 : m57.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h57 := field_prefix b l57.stable l57.image 57 l57.pc
    (ptr := state.frame) (address := state.frame) (.Regidx 1) (.Regidx 2) 0 rfl (BitVec.add_zero _)
    (loan := (.wordAt (show Slot state state.frame from by simpa [word] using (scratch b 0 (by decide) (by decide))))) (show Slot state state.frame from by simpa [word] using (scratch b 0 (by decide) (by decide))).aligned
    (fun u regs => reg2 u _ (prep_read r57_2 regs (by decide))) .x1 rfl (by decide) put1
  have v57 : mappedBytes (p.view m57) state.frame 8 = stop := val57
  rw [v57, observe57 _ _ _ r57_2] at h57
  let m58 := writeAdvanced base 57 m57 .x1 (stop)
  have l58 : Live p s base m58 58 := l57.written .x1 _ rfl rfl
  change Prefix p base stop state m57 [event base 57 (some (state.frame,8))] m58 at h57
  have r58_2 : m58.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h58 := field_prefix b l58.stable l58.image 58 l58.pc
    (ptr := state.frame) (address := (state.frame+8#64)) (.Regidx 9) (.Regidx 2) 8 rfl rfl
    (loan := (.wordAt (scratch b 8 (by decide) (by decide)))) (scratch b 8 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r58_2 regs (by decide))) .x9 rfl (by decide) put9
  have v58 : mappedBytes (p.view m58) (state.frame+8#64) 8 = state.saved .x9 := val58
  rw [v58, observe58 _ _ _ r58_2] at h58
  let m59 := writeAdvanced base 58 m58 .x9 (state.saved .x9)
  have l59 : Live p s base m59 59 := l58.written .x9 _ rfl rfl
  change Prefix p base stop state m58 [event base 58 (some ((state.frame+8#64),8))] m59 at h58
  have r59_2 : m59.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m59,m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h59 := field_prefix b l59.stable l59.image 59 l59.pc
    (ptr := state.frame) (address := (state.frame+16#64)) (.Regidx 18) (.Regidx 2) 16 rfl rfl
    (loan := (.wordAt (scratch b 16 (by decide) (by decide)))) (scratch b 16 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r59_2 regs (by decide))) .x18 rfl (by decide) put18
  have v59 : mappedBytes (p.view m59) (state.frame+16#64) 8 = state.saved .x18 := val59
  rw [v59, observe59 _ _ _ r59_2] at h59
  let m60 := writeAdvanced base 59 m59 .x18 (state.saved .x18)
  have l60 : Live p s base m60 60 := l59.written .x18 _ rfl rfl
  change Prefix p base stop state m59 [event base 59 (some ((state.frame+16#64),8))] m60 at h59
  have r60_2 : m60.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m60,m59,m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h60 := field_prefix b l60.stable l60.image 60 l60.pc
    (ptr := state.frame) (address := (state.frame+24#64)) (.Regidx 19) (.Regidx 2) 24 rfl rfl
    (loan := (.wordAt (scratch b 24 (by decide) (by decide)))) (scratch b 24 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r60_2 regs (by decide))) .x19 rfl (by decide) put19
  have v60 : mappedBytes (p.view m60) (state.frame+24#64) 8 = state.saved .x19 := val60
  rw [v60, observe60 _ _ _ r60_2] at h60
  let m61 := writeAdvanced base 60 m60 .x19 (state.saved .x19)
  have l61 : Live p s base m61 61 := l60.written .x19 _ rfl rfl
  change Prefix p base stop state m60 [event base 60 (some ((state.frame+24#64),8))] m61 at h60
  have r61_2 : m61.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h61 := field_prefix b l61.stable l61.image 61 l61.pc
    (ptr := state.frame) (address := (state.frame+32#64)) (.Regidx 20) (.Regidx 2) 32 rfl rfl
    (loan := (.wordAt (scratch b 32 (by decide) (by decide)))) (scratch b 32 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r61_2 regs (by decide))) .x20 rfl (by decide) put20
  have v61 : mappedBytes (p.view m61) (state.frame+32#64) 8 = state.saved .x20 := val61
  rw [v61, observe61 _ _ _ r61_2] at h61
  let m62 := writeAdvanced base 61 m61 .x20 (state.saved .x20)
  have l62 : Live p s base m62 62 := l61.written .x20 _ rfl rfl
  change Prefix p base stop state m61 [event base 61 (some ((state.frame+32#64),8))] m62 at h61
  have r62_2 : m62.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m62,m61,m60,m59,m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h62 := field_prefix b l62.stable l62.image 62 l62.pc
    (ptr := state.frame) (address := (state.frame+40#64)) (.Regidx 21) (.Regidx 2) 40 rfl rfl
    (loan := (.wordAt (scratch b 40 (by decide) (by decide)))) (scratch b 40 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r62_2 regs (by decide))) .x21 rfl (by decide) put21
  have v62 : mappedBytes (p.view m62) (state.frame+40#64) 8 = state.saved .x21 := val62
  rw [v62, observe62 _ _ _ r62_2] at h62
  let m63 := writeAdvanced base 62 m62 .x21 (state.saved .x21)
  have l63 : Live p s base m63 63 := l62.written .x21 _ rfl rfl
  change Prefix p base stop state m62 [event base 62 (some ((state.frame+40#64),8))] m63 at h62
  have r63_2 : m63.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m63,m62,m61,m60,m59,m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h63 := field_prefix b l63.stable l63.image 63 l63.pc
    (ptr := state.frame) (address := (state.frame+48#64)) (.Regidx 22) (.Regidx 2) 48 rfl rfl
    (loan := (.wordAt (scratch b 48 (by decide) (by decide)))) (scratch b 48 (by decide) (by decide)).aligned
    (fun u regs => reg2 u _ (prep_read r63_2 regs (by decide))) .x22 rfl (by decide) put22
  have v63 : mappedBytes (p.view m63) (state.frame+48#64) 8 = state.saved .x22 := val63
  rw [v63, observe63 _ _ _ r63_2] at h63
  let m64 := writeAdvanced base 63 m63 .x22 (state.saved .x22)
  have l64 : Live p s base m64 64 := l63.written .x22 _ rfl rfl
  change Prefix p base stop state m63 [event base 63 (some ((state.frame+48#64),8))] m64 at h63
  have r64_2 : m64.regs.get? .x2 = some (state.frame) := by
    simp (disch := decide) only [m64,m63,m62,m61,m60,m59,m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h64 := op64 b l64 r64_2
  have back : state.frame + 208#64 = state.sp := by simp [Args.frame,BitVec.sub_add_cancel]
  rw [back] at h64
  let m65 := writeAdvanced base 64 m64 .x2 (state.sp)
  have l65 : Live p s base m65 65 := l64.written .x2 _ rfl rfl
  change Prefix p base stop state m64 [event base 64] m65 at h64
  have r65_1 : m65.regs.get? .x1 = some (stop) := by
    simp (disch := decide) only [m65,m64,m63,m62,m61,m60,m59,m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have h65 := return_prefix b 65 rfl l65.stable l65.image l65.pc r65_1
  rw [observe_quiet _ _ _ (by decide)] at h65
  let m66 := jumpAdvanced base 65 m65 stop
  have l66 : Stable p s m66 := stable_jump l65.stable
  have r66_1 : m66.regs.get? .x1 = some (stop) := by
    simp (disch := decide) only [m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r66_2 : m66.regs.get? .x2 = some (state.sp) := by
    simp (disch := decide) only [m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r66_10 : m66.regs.get? .x10 = some (status) := by
    simp (disch := decide) only [m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r66_9 : m66.regs.get? .x9 = some (state.saved .x9) := by
    simp (disch := decide) only [m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r66_18 : m66.regs.get? .x18 = some (state.saved .x18) := by
    simp (disch := decide) only [m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r66_19 : m66.regs.get? .x19 = some (state.saved .x19) := by
    simp (disch := decide) only [m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r66_20 : m66.regs.get? .x20 = some (state.saved .x20) := by
    simp (disch := decide) only [m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r66_21 : m66.regs.get? .x21 = some (state.saved .x21) := by
    simp (disch := decide) only [m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  have r66_22 : m66.regs.get? .x22 = some (state.saved .x22) := by
    simp (disch := decide) only [m66,m65,m64,m63,m62,m61,m60,m59,m58,m57,stored,patch_regs,writeAdvanced,finishAt,prepared,
      jumpAdvanced,fallthrough,read_put,read_put_other,in2,in10]
  exact ⟨m66,h57.append (h58.append (h59.append (h60.append (h61.append (h62.append (h63.append (h64.append (h65)))))))),l66,read_put _ _ _,r66_1,r66_2,r66_10,r66_9,r66_18,r66_19,r66_20,r66_21,r66_22,rfl⟩

end Libp2p.ShellUdpRead.RISCV64
