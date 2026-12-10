import Proofs.VarintGetX86_64

namespace Libp2p.VarintGet.X86_64

open X86
open ShellSize.X86_64 (mov_load zero_reg32 conditional_branch checked_branch)

def entrySites : List Site := [0, 1, 2, 3, 4]

def loadWord (s : Cpu) (dst : GPR) (displacement width : Val) : Cpu :=
  (s.setReg .q dst (s.mem.readSize .q (s.regs.get .rsi + displacement))).setRip (s.rip + width)

def clear (s : Cpu) (dst : GPR) (width : Val) : Cpu :=
  ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d dst 0).setRip
    (s.rip + width)

def loopStart (s : Cpu) : Cpu :=
  clear (clear (clear (loadWord (loadWord s .r11 8 4) .rsi 0 3) .r8 3) .r9 3) .rcx 2

private theorem entry_original (s : Cpu) (run : s.ms = none) :
    stepAt 0 s = loadWord s .r11 8 4 := mov_load _ _ _ _ _ run

private theorem entry_staged (s : Cpu) (run : s.ms = none) :
    stepAt 1 s = loadWord s .rsi 0 3 := mov_load _ _ _ _ _ run

private theorem entry_clear_value (s : Cpu) (run : s.ms = none) :
    stepAt 2 s = clear s .r8 3 := zero_reg32 _ _ _ run

private theorem entry_clear_count (s : Cpu) (run : s.ms = none) :
    stepAt 3 s = clear s .r9 3 := zero_reg32 _ _ _ run

private theorem entry_clear_shift (s : Cpu) (run : s.ms = none) :
    stepAt 4 s = clear s .rcx 2 := zero_reg32 _ _ _ run

@[simp] theorem loadWord_running (s : Cpu) (dst : GPR) (disp width : Val) :
    (loadWord s dst disp width).ms = s.ms := rfl

@[simp] theorem clear_running (s : Cpu) (dst : GPR) (width : Val) :
    (clear s dst width).ms = s.ms := rfl

@[simp] theorem loadWord_memory (s : Cpu) (dst : GPR) (disp width : Val) :
    (loadWord s dst disp width).mem = s.mem := rfl

@[simp] theorem clear_memory (s : Cpu) (dst : GPR) (width : Val) :
    (clear s dst width).mem = s.mem := rfl

@[simp] theorem loadWord_pc (s : Cpu) (dst : GPR) (disp width : Val) :
    (loadWord s dst disp width).rip = s.rip + width := rfl

@[simp] theorem clear_pc (s : Cpu) (dst : GPR) (width : Val) :
    (clear s dst width).rip = s.rip + width := rfl

theorem entry_replay (s : Cpu) (run : s.ms = none) :
    (replay entrySites s).1 = loopStart s := by
  simp only [entrySites, replay, entry_original, entry_staged, entry_clear_value,
    entry_clear_count, entry_clear_shift, loadWord_running, clear_running, run, loopStart]

theorem entry_valid (base : Val) (s : Cpu) (atEntry : ValidAt base 0 s) :
    ValidPath base entrySites s := by
  obtain ⟨loaded, running, pc⟩ := atEntry
  simp only [entrySites, ValidPath, entry_original, entry_staged, entry_clear_value,
    entry_clear_count, loadWord_running, clear_running, running, ValidAt, loadWord_memory,
    clear_memory, loadWord_pc, clear_pc, loaded, pc, and_self, and_true, true_and,
    BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl, rfl⟩

def headSites : List Site := [5, 6]

def comparedExtent (s : Cpu) : Cpu :=
  (s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .rsi) s.flags)).setRip (s.rip + 3)

private theorem head_compare (s : Cpu) (run : s.ms = none) :
    stepAt 5 s = comparedExtent s := compare_extent s run

private theorem head_branch (s : Cpu) (run : s.ms = none) :
    stepAt 6 (comparedExtent s) =
      if (s.regs.get .rsi).toNat ≤ (s.regs.get .r9).toNat then
        (comparedExtent s).setRipChecked (s.rip + 84)
      else (comparedExtent s).setRip (s.rip + 5) := by
  change step ⟨.jcc .ae 79, 2⟩ (comparedExtent s) = _
  rw [conditional_branch _ _ _ _ (show (comparedExtent s).ms = none from run)]
  rw [show (comparedExtent s).flags =
    Flags.sub .q (s.regs.get .r9) (s.regs.get .rsi) s.flags from rfl, branch_extent]
  have pc : (comparedExtent s).rip = s.rip + 3 := rfl
  rw [pc]
  simp only [BitVec.add_assoc, decide_eq_true_eq]
  rfl

theorem head_valid (base : Val) (s : Cpu) (atHead : ValidAt base 5 s) :
    ValidPath base headSites s := by
  obtain ⟨loaded, running, pc⟩ := atHead
  refine ⟨⟨loaded, running, pc⟩, ?_, trivial⟩
  rw [head_compare s running]
  refine ⟨loaded, running, ?_⟩
  change s.rip + 3 = _
  rw [pc, BitVec.add_assoc]
  rfl

theorem head_replay (base : Val) (s : Cpu) (atHead : ValidAt base 5 s)
    (target : canonical (base + 99) = true) :
    let next := (replay headSites s).1
    next.mem = s.mem ∧ next.regs = s.regs ∧ next.ms = none ∧
      next.rip = if (s.regs.get .rsi).toNat ≤ (s.regs.get .r9).toNat then base + 99 else base + 20 := by
  obtain ⟨_, running, pc⟩ := atHead
  simp only [headSites, replay, head_compare s running, head_branch s running]
  have taken : s.rip + 84 = base + 99 := by rw [pc, BitVec.add_assoc]; rfl
  have fallthrough : s.rip + 5 = base + 20 := by rw [pc, BitVec.add_assoc]; rfl
  split
  · rw [taken, checked_branch _ _ target]
    exact ⟨rfl, rfl, running, rfl⟩
  · rw [fallthrough]
    exact ⟨rfl, rfl, running, rfl⟩

def readSites : List Site := [7, 8, 9, 10]

def loadedByte (s : Cpu) : Val :=
  Value.trunc .b (s.mem.readSize .b (s.regs.get .rdi + s.regs.get .r9))

def afterByte (s : Cpu) : Cpu :=
  (s.setReg .d .r10 (loadedByte s)).setRip (s.rip + 5)

def afterIndex (s : Cpu) : Cpu :=
  let t := afterByte s
  ((t.setFlags (Flags.inc .q (s.regs.get .r9) t.flags)).setReg .q .r9
    (s.regs.get .r9 + 1)).setRip (t.rip + 3)

def comparedIndex (s : Cpu) : Cpu :=
  let t := afterIndex s
  (t.setFlags (Flags.sub .q (s.regs.get .r9 + 1) 10 t.flags)).setRip (t.rip + 4)

private theorem site_load (s : Cpu) (run : s.ms = none) :
    stepAt 7 s = afterByte s := load_prefix s run

private theorem site_inc (s : Cpu) (run : s.ms = none) :
    stepAt 8 (afterByte s) = afterIndex s :=
  increment (afterByte s) .r9 3 run

private theorem site_index_compare (s : Cpu) (run : s.ms = none) :
    stepAt 9 (afterIndex s) = comparedIndex s := by
  change step ⟨.bin .cmp .q (.reg .r9) (.imm 10), 4⟩ (afterIndex s) = _
  rw [cmp_imm (afterIndex s) .q .r9 10 4 (show (afterIndex s).ms = none from run), ShellSize.X86_64.trunc_quad, ShellSize.X86_64.trunc_quad]
  rfl

theorem read_valid (base : Val) (s : Cpu) (atRead : ValidAt base 7 s) :
    ValidPath base readSites s := by
  obtain ⟨loaded, running, pc⟩ := atRead
  simp only [readSites, ValidPath, site_load s running, site_inc s running,
    site_index_compare s running, ValidAt]
  change (ImageLoaded base s.mem ∧ s.ms = none ∧ s.rip = _) ∧
    (ImageLoaded base s.mem ∧ s.ms = none ∧ s.rip + 5 = _) ∧
    (ImageLoaded base s.mem ∧ s.ms = none ∧ s.rip + 5 + 3 = _) ∧
    (ImageLoaded base s.mem ∧ s.ms = none ∧ s.rip + 5 + 3 + 4 = _) ∧ True
  simp only [loaded, running, pc, true_and, and_true, BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl⟩

theorem equality_flag (f : Flags) (a b : Val) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult,
    ShellSize.X86_64.trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, BitVec.sub_eq_iff_eq_add]
  change a = 0#64 + b ↔ a = b
  rw [BitVec.zero_add]

theorem read_replay (base : Val) (s : Cpu) (atRead : ValidAt base 7 s)
    (target : canonical (base + 60) = true) :
    (replay readSites s).1 =
      (comparedIndex s).setRip (if s.regs.get .r9 + 1 = 10 then base + 60 else base + 34) := by
  obtain ⟨_, running, pc⟩ := atRead
  simp only [readSites, replay, site_load s running, site_inc s running,
    site_index_compare s running]
  change step ⟨.jcc .e 26, 2⟩ (comparedIndex s) = _
  rw [conditional_branch _ _ _ _ (show (comparedIndex s).ms = none from running)]
  rw [show (comparedIndex s).flags = Flags.sub .q (s.regs.get .r9 + 1) 10 (afterIndex s).flags
    from rfl, equality_flag]
  have indexPc : (comparedIndex s).rip = base + 32 := by
    change s.rip + 5 + 3 + 4 = _
    rw [pc]
    simp only [BitVec.add_assoc]
    rfl
  simp only [indexPc, decide_eq_true_eq, BitVec.add_assoc]
  split
  · exact checked_branch _ _ target
  · rfl

end Libp2p.VarintGet.X86_64
