import Proofs.YamuxHeaderX86_64Steps

namespace Libp2p.YamuxHeader.X86_64
open X86

def loadInputs (s : Cpu) : Cpu :=
  step ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx}), 3⟩
    (step ⟨.mov .q (.reg .r11) (.mem {base := some .rdx}), 3⟩
      (step ⟨.mov .q (.reg .r10) (.mem {base := some .rsi}), 3⟩
        (step ⟨.mov .q (.reg .r9) (.mem {base := some .rdi}), 3⟩ s)))

theorem loadInputs_effect (s : Cpu) (running : s.ms = none) :
    let t := loadInputs s
    t.regs = { s.regs with r9 := (s.mem.readSize .q s.regs.rdi), r10 := (s.mem.readSize .q s.regs.rsi), r11 := (s.mem.readSize .q s.regs.rdx), rcx := (s.mem.readSize .q s.regs.rcx) } ∧
    t.rip = s.rip + 12#64 ∧ t.mem = s.mem ∧ t.ms = none := by
  let a := step ⟨.mov .q (.reg .r9) (.mem {base := some .rdi}), 3⟩ s
  obtain ⟨ar, ap, am, ax⟩ := load_r9_effect s running
  change a.regs = _ at ar
  change a.rip = _ at ap
  change a.mem = _ at am
  change a.ms = _ at ax
  let b := step ⟨.mov .q (.reg .r10) (.mem {base := some .rsi}), 3⟩ a
  obtain ⟨br, bp, bm, bx⟩ := load_r10_effect a ax
  change b.regs = _ at br
  change b.rip = _ at bp
  change b.mem = _ at bm
  change b.ms = _ at bx
  let c := step ⟨.mov .q (.reg .r11) (.mem {base := some .rdx}), 3⟩ b
  obtain ⟨cr, cp, cm, cx⟩ := load_r11_effect b bx
  change c.regs = _ at cr
  change c.rip = _ at cp
  change c.mem = _ at cm
  change c.ms = _ at cx
  obtain ⟨dr, dp, dm, dx⟩ := load_rcx_effect c cx
  change (step ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx}), 3⟩ c).regs = _ ∧
    (step ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx}), 3⟩ c).rip = _ ∧
    (step ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx}), 3⟩ c).mem = _ ∧
    (step ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx}), 3⟩ c).ms = _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dr, cr, br, ar]
    simp [cm, bm, am]
  · rw [dp, cp, bp, ap]
    simp [BitVec.add_assoc]
  · rw [dm, cm, bm, am]
  · exact dx

end Libp2p.YamuxHeader.X86_64
