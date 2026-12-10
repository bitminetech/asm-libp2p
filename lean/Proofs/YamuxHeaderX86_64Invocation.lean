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

def flagWord (s : Cpu) := Value.writeView .w s.regs.r10
  (Flags.rotResult .rol .w (Value.trunc .w s.regs.r10) s.flags.cf 8)
def idWord (s : Cpu) := Value.writeView .d s.regs.r11 (Value.bswap .d (Value.trunc .d s.regs.r11))
def lengthWord (s : Cpu) := Value.writeView .d s.regs.rcx (Value.bswap .d (Value.trunc .d s.regs.rcx))

def storeFields (s : Cpu) : Cpu :=
  [⟨.mov .b (.mem {base := some .r8}) (.imm 0), 4⟩,
   ⟨.mov .b (.mem {base := some .r8, disp := 1}) (.reg .r9), 4⟩,
   ⟨.rot .rol .w (.reg .r10) (.imm8 8), 5⟩,
   ⟨.mov .w (.mem {base := some .r8, disp := 2}) (.reg .r10), 5⟩,
   ⟨.bswap .d .r11, 3⟩,
   ⟨.mov .d (.mem {base := some .r8, disp := 4}) (.reg .r11), 4⟩,
   ⟨.bswap .d .rcx, 2⟩,
   ⟨.mov .d (.mem {base := some .r8, disp := 8}) (.reg .rcx), 4⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩].foldl (fun state instr => step instr state) s

theorem storeFields_effect (s : Cpu) (running : s.ms = none) :
    let t := storeFields s
    t.regs = { s.regs with r10 := (flagWord s), r11 := (idWord s), rcx := (lengthWord s), rax := 0 } ∧
    t.rip = s.rip + 33#64 ∧ t.ms = none ∧
    t.mem = ((((s.mem.writeSize .b s.regs.r8 0).writeSize .b (s.regs.r8 + 1) (Value.trunc .b s.regs.r9)).writeSize .w
      (s.regs.r8 + 2) (Value.trunc .w (flagWord s))).writeSize .d
      (s.regs.r8 + 4) (Value.trunc .d (idWord s))).writeSize .d
      (s.regs.r8 + 8) (Value.trunc .d (lengthWord s)) := by
  let a0 := step ⟨.mov .b (.mem {base := some .r8}) (.imm 0), 4⟩ s
  obtain ⟨m0, p0, r0, x0⟩ := store_version_effect s running
  change a0.regs = _ at r0
  change a0.rip = _ at p0
  change a0.mem = _ at m0
  change a0.ms = _ at x0
  let a1 := step ⟨.mov .b (.mem {base := some .r8, disp := 1}) (.reg .r9), 4⟩ a0
  obtain ⟨m1, p1, r1, x1⟩ := store_type_effect a0 x0
  change a1.regs = _ at r1
  change a1.rip = _ at p1
  change a1.mem = _ at m1
  change a1.ms = _ at x1
  let a2 := step ⟨.rot .rol .w (.reg .r10) (.imm8 8), 5⟩ a1
  obtain ⟨r2, p2, m2, x2⟩ := rotate_flags_effect a1 x1
  change a2.regs = _ at r2
  change a2.rip = _ at p2
  change a2.mem = _ at m2
  change a2.ms = _ at x2
  let a3 := step ⟨.mov .w (.mem {base := some .r8, disp := 2}) (.reg .r10), 5⟩ a2
  obtain ⟨m3, p3, r3, x3⟩ := store_flags_effect a2 x2
  change a3.regs = _ at r3
  change a3.rip = _ at p3
  change a3.mem = _ at m3
  change a3.ms = _ at x3
  let a4 := step ⟨.bswap .d .r11, 3⟩ a3
  obtain ⟨r4, p4, m4, x4⟩ := bswap_id_effect a3 x3
  change a4.regs = _ at r4
  change a4.rip = _ at p4
  change a4.mem = _ at m4
  change a4.ms = _ at x4
  let a5 := step ⟨.mov .d (.mem {base := some .r8, disp := 4}) (.reg .r11), 4⟩ a4
  obtain ⟨m5, p5, r5, x5⟩ := store_id_effect a4 x4
  change a5.regs = _ at r5
  change a5.rip = _ at p5
  change a5.mem = _ at m5
  change a5.ms = _ at x5
  let a6 := step ⟨.bswap .d .rcx, 2⟩ a5
  obtain ⟨r6, p6, m6, x6⟩ := bswap_length_effect a5 x5
  change a6.regs = _ at r6
  change a6.rip = _ at p6
  change a6.mem = _ at m6
  change a6.ms = _ at x6
  let a7 := step ⟨.mov .d (.mem {base := some .r8, disp := 8}) (.reg .rcx), 4⟩ a6
  obtain ⟨m7, p7, r7, x7⟩ := store_length_effect a6 x6
  change a7.regs = _ at r7
  change a7.rip = _ at p7
  change a7.mem = _ at m7
  change a7.ms = _ at x7
  let a8 := step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ a7
  obtain ⟨r8, p8, m8, x8⟩ := zero_effect a7 x7
  change a8.regs = _ at r8
  change a8.rip = _ at p8
  change a8.mem = _ at m8
  change a8.ms = _ at x8
  change a8.regs = _ ∧ a8.rip = _ ∧ a8.ms = _ ∧ a8.mem = _
  refine ⟨?_, ?_, x8, ?_⟩
  · rw [r8, r7, r6, r5, r4, r3, r2, r1, r0]
    simp [flagWord, idWord, lengthWord, Flags.rotResult]
  · rw [p8, p7, p6, p5, p4, p3, p2, p1, p0]
    simp [BitVec.add_assoc]
  · rw [m8, m7, m6, m5, m4, m3, m2, m1, m0]
    simp [r6, r5, r4, r3, r2, r1, r0, flagWord, idWord, lengthWord, Flags.rotResult]

def outputMemory (s : Cpu) : Mem :=
  let pre := loadInputs s
  ((((pre.mem.writeSize .b pre.regs.r8 0).writeSize .b (pre.regs.r8 + 1) (Value.trunc .b pre.regs.r9)).writeSize .w
    (pre.regs.r8 + 2) (Value.trunc .w (flagWord pre))).writeSize .d
    (pre.regs.r8 + 4) (Value.trunc .d (idWord pre))).writeSize .d
    (pre.regs.r8 + 8) (Value.trunc .d (lengthWord pre))

def executeCall (s : Cpu) : Cpu := step ⟨.ret, 1⟩ (storeFields (loadInputs s))

theorem executeCall_effect (s : Cpu) (running : s.ms = none)
    (target : canonical ((outputMemory s).readSize .q s.regs.rsp) = true) :
    let t := executeCall s
    t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.rip = (outputMemory s).readSize .q s.regs.rsp ∧
    t.mem = outputMemory s ∧ t.ms = none := by
  let pre := loadInputs s
  obtain ⟨lr, _, lm, lx⟩ := loadInputs_effect s running
  obtain ⟨sr, _, sx, sm⟩ := storeFields_effect pre lx
  have memory : (storeFields pre).mem = outputMemory s := by
    exact sm
  have stack : (storeFields pre).regs.rsp = s.regs.rsp := by
    rw [sr, lr]
  have valid : canonical ((storeFields pre).mem.readSize .q (storeFields pre).regs.rsp) = true := by
    rw [memory, stack]
    exact target
  obtain ⟨rip, mem, regs, status⟩ := return_effect (storeFields pre) sx valid
  change (step ⟨.ret, 1⟩ (storeFields pre)).regs.rax = 0 ∧
    (step ⟨.ret, 1⟩ (storeFields pre)).regs.rsp = s.regs.rsp + 8 ∧
    (step ⟨.ret, 1⟩ (storeFields pre)).rip = (outputMemory s).readSize .q s.regs.rsp ∧
    (step ⟨.ret, 1⟩ (storeFields pre)).mem = outputMemory s ∧
    (step ⟨.ret, 1⟩ (storeFields pre)).ms = none
  refine ⟨?_, ?_, ?_, ?_, status⟩
  · rw [regs, sr]
  · rw [regs, stack]
  · rw [rip, memory, stack]
  · rw [mem, memory]

/-- The call preserves the callee-saved integer registers of the supported ABIs. -/
theorem executeCall_callee_saved (s : Cpu) (running : s.ms = none)
    (target : canonical ((outputMemory s).readSize .q s.regs.rsp) = true) :
    let t := executeCall s
    t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
    t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
    t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
    t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi := by
  let pre := loadInputs s
  obtain ⟨lr, _, _, lx⟩ := loadInputs_effect s running
  obtain ⟨sr, _, sx, sm⟩ := storeFields_effect pre lx
  have memory : (storeFields pre).mem = outputMemory s := sm
  have stack : (storeFields pre).regs.rsp = s.regs.rsp := by rw [sr, lr]
  have valid : canonical ((storeFields pre).mem.readSize .q (storeFields pre).regs.rsp) = true := by
    rw [memory, stack]
    exact target
  obtain ⟨_, _, regs, _⟩ := return_effect (storeFields pre) sx valid
  change (step ⟨.ret, 1⟩ (storeFields pre)).regs.rbx = _ ∧
    (step ⟨.ret, 1⟩ (storeFields pre)).regs.rbp = _ ∧
    (step ⟨.ret, 1⟩ (storeFields pre)).regs.r12 = _ ∧
    (step ⟨.ret, 1⟩ (storeFields pre)).regs.r13 = _ ∧
    (step ⟨.ret, 1⟩ (storeFields pre)).regs.r14 = _ ∧
    (step ⟨.ret, 1⟩ (storeFields pre)).regs.r15 = _ ∧
    (step ⟨.ret, 1⟩ (storeFields pre)).regs.rdi = _ ∧
    (step ⟨.ret, 1⟩ (storeFields pre)).regs.rsi = _
  rw [regs, sr, lr]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Libp2p.YamuxHeader.X86_64
