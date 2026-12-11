import Proofs.ShellAddressX86_64Steps

namespace Libp2p.ShellAddress.X86_64
open X86
open ShellSockaddr (Layout familyPrefix)
open ShellSockaddr.X86_64 (load)
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem extentValue (s : Cpu) : Value.trunc .d (s.mem.readSize .d s.regs.rsi) =
    (value s).extent.setWidth 64 := dword _

theorem validateExtent {layout : Layout} {base : Val} {s : Cpu} (e : Entry layout base s) :
    ∃ t, Stable s t ∧ t.mem = s.mem ∧
      t.rip = sitePC layout base (if (value s).extent == 16 then 17 else if (value s).extent == 28 then 5 else 33) ∧
      Traverses layout base s (if (value s).extent == 16 then [0,1,2] else [0,1,2,3,4]) s t := by
  let n := (value s).extent
  let a := (s.setReg .d .rax (n.setWidth 64)).setRip (sitePC layout base 1)
  have ha : Stable s a := ((Stable.start e).setReg .d .rax _ (by simp)).movePC _
  have pca : a.rip = sitePC layout base 1 := rfl
  have word : a.regs.rax.setWidth 32 = n := by
    change ((s.setReg .d .rax (n.setWidth 64)).regs.get .rax).setWidth 32 = n
    rw [regs_write, widened, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  have step0 : Site layout base s s a 0 := by
    refine advanceAt e (Stable.start e) 0 (by cases layout <;> exact e.pc.trans (by simp [sitePC, offsets, isMac])) ?_
    change step ⟨.mov .d (.reg .rax) (.mem {base := some .rsi}),2⟩ s =
      (s.setReg .d .rax (n.setWidth 64)).setRip (s.rip + 2)
    rw [load _ _ _ _ _ _ e.running]
    simp [Regs.get, Cpu.setReg, Regs.set, Value.writeView, extentValue, widened, n]
  let b := compare32 a .rax 16 3
  have hb : Stable s b := (ha.setFlags _).movePC _
  have pcb : b.rip = sitePC layout base 2 := by
    exact (congrArg (· + 3#64) pca).trans (adjacent layout base 1)
  have step1 : Site layout base s a b 1 := by
    apply onSite e ha 1 pca
    exact cmp32 _ _ _ _ ha.running
  have cb : Cc.eval .e b.flags = (n == 16) := by
    rw [cc32]
    exact congrArg (· == (16 : BitVec 32)) word
  by_cases four : n = 16
  · let t := b.setRip (sitePC layout base 17)
    have step2 : Site layout base s b t 2 := by
      apply conditionAt e hb 2 17 pcb .e (if isMac layout then 46 else 44) 2 true
      · cases layout <;> rfl
      · rw [cb, four]
        rfl
      · cases layout <;> simp [sitePC, offsets, isMac, BitVec.add_assoc] <;> rfl
    refine ⟨t, hb.movePC _, rfl, ?_, ?_⟩
    · simp [t, ← show n = (value s).extent from rfl, four]
    · have run : Traverses layout base s [0,1,2] s t := .cons step0 (.cons step1 (.cons step2 (.nil _ _ _ _)))
      simpa [← show n = (value s).extent from rfl, four] using run
  · let c := b.setRip (sitePC layout base 3)
    let d := compare32 c .rax 28 3
    have hc : Stable s c := hb.movePC _
    have hd : Stable s d := (hc.setFlags _).movePC _
    have pcd : d.rip = sitePC layout base 4 := adjacent layout base 3
    have step2 : Site layout base s b c 2 := by
      apply conditionAt e hb 2 3 pcb .e (if isMac layout then 46 else 44) 2 false
      · cases layout <;> rfl
      · rw [cb]
        simpa using four
      · simpa using adjacent layout base 2
    have step3 : Site layout base s c d 3 := by
      apply onSite e hc 3 rfl
      exact cmp32 _ _ _ _ hc.running
    have cd : Cc.eval .ne d.flags = !(n == 28) := by
      rw [branchNE, cc32]
      exact congrArg (fun w : BitVec 32 => !(w == 28)) word
    let t := d.setRip (sitePC layout base (if n == 28 then 5 else 33))
    have step4 : Site layout base s d t 4 := by
      by_cases six : n = 28
      · have yes : (n == 28) = true := by rw [six]; rfl
        unfold t
        rw [yes]
        apply conditionAt e hd 4 5 pcd .ne (if isMac layout then 97 else 93) 2 false
        · cases layout <;> rfl
        · rw [cd, yes]; rfl
        · simpa using adjacent layout base 4
      · have no : (n == 28) = false := by simpa using six
        unfold t
        rw [no]
        apply conditionAt e hd 4 33 pcd .ne (if isMac layout then 97 else 93) 2 true
        · cases layout <;> rfl
        · rw [cd, no]; rfl
        · cases layout <;> simp [sitePC, offsets, isMac, BitVec.add_assoc] <;> rfl
    have no : (n == 16) = false := by simpa using four
    refine ⟨t, hd.movePC _, rfl, ?_, ?_⟩
    · change t.rip = sitePC layout base (if n == 16 then 17 else if n == 28 then 5 else 33)
      rw [no]
      rfl
    · change Traverses layout base s (if n == 16 then [0,1,2] else [0,1,2,3,4]) s t
      rw [no]
      exact .cons step0 (.cons step1 (.cons step2 (.cons step3 (.cons step4 (.nil _ _ _ _)))))


private theorem equalHalf (x y : BitVec 16) :
    (((x.setWidth 64 : Val).setWidth 32 : BitVec 32) == ((y.setWidth 64 : Val).setWidth 32 : BitVec 32)) =
      (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro same
    have h := congrArg (fun b : BitVec 32 => b.setWidth 16) same
    simpa [BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 32),
      BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 64)] using h
  · rintro rfl
    rfl

theorem validateHeaderV4 {layout : Layout} {base : Val} {s a : Cpu}
    (e : Entry layout base s) (h : Stable s a) (mem : a.mem = s.mem)
    (pc : a.rip = sitePC layout base 17) :
    ∃ t, Stable s t ∧ t.mem = s.mem ∧
      t.rip = sitePC layout base (if (value s).header == familyPrefix layout false then 20 else 33) ∧
      Traverses layout base s [17,18,19] a t := by
  let raw := (value s).header
  let family := familyPrefix layout false
  let width := if isMac layout then 5 else 3
  let b := (a.setReg .d .rax (raw.setWidth 64)).setRip (sitePC layout base 18)
  let c := compare32 b .rax (family.setWidth 64) width
  have hb : Stable s b := (h.setReg .d .rax (raw.setWidth 64) (by simp)).movePC (sitePC layout base 18)
  have hc : Stable s c := (hb.setFlags _).movePC _
  have lenB : (instructions layout)[18]!.len = width := by cases layout <;> rfl
  have pcb : b.rip = sitePC layout base 18 := rfl
  have pcc : c.rip = sitePC layout base 19 := by
    change sitePC layout base 18 + BitVec.ofNat 64 width = _
    have next := adjacent layout base 18
    change sitePC layout base 18 + BitVec.ofNat 64 (instructions layout)[18]!.len = _ at next
    rwa [lenB] at next
  have stepA : Site layout base s a b 17 := by
    refine advanceAt e h 17 pc ?_
    change step ⟨.movx .zero .d .w .rax (input 0),3⟩ a =
      (a.setReg .d .rax (raw.setWidth 64)).setRip (a.rip + 3)
    rw [loadHalf _ _ _ _ h.running]
    simp [h.input, mem, raw, value]
  have stepB : Site layout base s b c 18 := by
    apply onSite e hb 18 pcb
    have enc : (instructions layout)[18]! = ⟨.bin .cmp .d (.reg .rax) (.imm (family.setWidth 64)), width⟩ := by
      cases layout <;> rfl
    change step (instructions layout)[18]! b = c
    rw [enc]
    exact cmp32 _ _ _ _ hb.running
  have cc : Cc.eval .ne c.flags = !(raw == family) := by
    rw [branchNE, cc32]
    have bReg : b.regs.get .rax = raw.setWidth 64 := by
      change (a.setReg .d .rax (raw.setWidth 64)).regs.get .rax = _
      rw [regs_write, widened16]
    rw [bReg, equalHalf]
  let t := c.setRip (sitePC layout base (if raw == family then 20 else 33))
  have stepC : Site layout base s c t 19 := by
    by_cases eq : raw = family
    · have yes : (raw == family) = true := by simp [eq]
      unfold t
      rw [yes]
      apply conditionAt e hc 19 20 pcc .ne 46 2 false
      · cases layout <;> rfl
      · rw [cc, yes]; rfl
      · cases layout <;> simp [sitePC, offsets, isMac, BitVec.add_assoc] <;> rfl
    · have no : (raw == family) = false := by simpa using eq
      unfold t
      rw [no]
      apply conditionAt e hc 19 33 pcc .ne 46 2 true
      · cases layout <;> rfl
      · rw [cc, no]; rfl
      · cases layout <;> simp [sitePC, offsets, isMac, BitVec.add_assoc] <;> rfl
  exact ⟨t, hc.movePC _, mem, rfl, .cons stepA (.cons stepB (.cons stepC (.nil _ _ _ _)))⟩

theorem validateHeaderV6 {layout : Layout} {base : Val} {s a : Cpu}
    (e : Entry layout base s) (h : Stable s a) (mem : a.mem = s.mem)
    (pc : a.rip = sitePC layout base 5) :
    ∃ t, Stable s t ∧ t.mem = s.mem ∧
      t.rip = sitePC layout base (if (value s).header == familyPrefix layout true then 8 else 33) ∧
      Traverses layout base s [5,6,7] a t := by
  let raw := (value s).header
  let family := familyPrefix layout true
  let width := if isMac layout then 5 else 3
  let b := (a.setReg .d .rax (raw.setWidth 64)).setRip (sitePC layout base 6)
  let c := compare32 b .rax (family.setWidth 64) width
  have hb : Stable s b := (h.setReg .d .rax (raw.setWidth 64) (by simp)).movePC (sitePC layout base 6)
  have hc : Stable s c := (hb.setFlags _).movePC _
  have lenB : (instructions layout)[6]!.len = width := by cases layout <;> rfl
  have pcb : b.rip = sitePC layout base 6 := rfl
  have pcc : c.rip = sitePC layout base 7 := by
    change sitePC layout base 6 + BitVec.ofNat 64 width = _
    have next := adjacent layout base 6
    change sitePC layout base 6 + BitVec.ofNat 64 (instructions layout)[6]!.len = _ at next
    rwa [lenB] at next
  have stepA : Site layout base s a b 5 := by
    refine advanceAt e h 5 pc ?_
    change step ⟨.movx .zero .d .w .rax (input 0),3⟩ a =
      (a.setReg .d .rax (raw.setWidth 64)).setRip (a.rip + 3)
    rw [loadHalf _ _ _ _ h.running]
    simp [h.input, mem, raw, value]
  have stepB : Site layout base s b c 6 := by
    apply onSite e hb 6 pcb
    have enc : (instructions layout)[6]! = ⟨.bin .cmp .d (.reg .rax) (.imm (family.setWidth 64)), width⟩ := by
      cases layout <;> rfl
    change step (instructions layout)[6]! b = c
    rw [enc]
    exact cmp32 _ _ _ _ hb.running
  have cc : Cc.eval .ne c.flags = !(raw == family) := by
    rw [branchNE, cc32]
    have bReg : b.regs.get .rax = raw.setWidth 64 := by
      change (a.setReg .d .rax (raw.setWidth 64)).regs.get .rax = _
      rw [regs_write, widened16]
    rw [bReg, equalHalf]
  let t := c.setRip (sitePC layout base (if raw == family then 8 else 33))
  have stepC : Site layout base s c t 7 := by
    by_cases eq : raw = family
    · have yes : (raw == family) = true := by simp [eq]
      unfold t
      rw [yes]
      apply conditionAt e hc 7 8 pcc .ne (if isMac layout then 87 else 85) 2 false
      · cases layout <;> rfl
      · rw [cc, yes]; rfl
      · cases layout <;> simp [sitePC, offsets, isMac, BitVec.add_assoc] <;> rfl
    · have no : (raw == family) = false := by simpa using eq
      unfold t
      rw [no]
      apply conditionAt e hc 7 33 pcc .ne (if isMac layout then 87 else 85) 2 true
      · cases layout <;> rfl
      · rw [cc, no]; rfl
      · cases layout <;> simp [sitePC, offsets, isMac, BitVec.add_assoc] <;> rfl
  exact ⟨t, hc.movePC _, mem, rfl, .cons stepA (.cons stepB (.cons stepC (.nil _ _ _ _)))⟩

end Libp2p.ShellAddress.X86_64
