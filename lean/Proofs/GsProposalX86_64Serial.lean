import Proofs.GsProposalX86_64Steps

namespace Libp2p.GsProposal.X86_64

open X86
open Libp2p.ShellSize.X86_64 (condition_below)
open Libp2p.VarintLength.X86_64 (writeN_outside may_readN)

def state1 (s : Cpu) : Cpu := effect 0 s
def state2 (s : Cpu) : Cpu := effect 1 (state1 s)
def state3 (s : Cpu) : Cpu := effect 2 (state2 s)
def state4 (s : Cpu) : Cpu := effect 3 (state3 s)
def state5 (s : Cpu) : Cpu := effect 4 (state4 s)
def state6 (s : Cpu) : Cpu := effect 5 (state5 s)
def state7 (s : Cpu) : Cpu := effect 6 (state6 s)
def state8 (s : Cpu) : Cpu := effect 7 (state7 s)
def state9 (s : Cpu) : Cpu := effect 8 (state8 s)
def state10 (s : Cpu) : Cpu := effect 9 (state9 s)
def state11 (s : Cpu) : Cpu := effect 10 (state10 s)
def state12 (s : Cpu) : Cpu := effect 11 (state11 s)
def state13 (s : Cpu) : Cpu := effect 12 (state12 s)

theorem row_selected (s : Cpu) (valid : Valid (v12 s) (v13 s)) :
    (state5 s).regs.rax = BitVec.ofNat 64 (row (chosen s)) := by
  change (if Cc.eval .b (Flags.sub .q (v12 s + v13 s) (index s) (state3 s).flags)
    then 0 else v12 s + v13 s - index s) = _
  rw [condition_below]
  simp only [decide_eq_true_eq, ← BitVec.lt_def]
  rw [show BitVec.ofNat 64 (row (chosen s)) = _ from (saturation (index := index s) valid).symm]
  by_cases h : index s ≤ v12 s + v13 s
  · simp [h, BitVec.not_lt.mpr h]
  · simp [h, by exact BitVec.not_le.mp h]

theorem index_scaled (s : Cpu) (valid : Valid (v12 s) (v13 s)) :
    (state6 s).regs.rax = BitVec.ofNat 64 (16 * row (chosen s)) := by
  change (state5 s).regs.rax <<< (4 : Nat) = _
  rw [row_selected s valid]
  generalize chosen s = v
  cases v <;> decide +kernel

theorem literal_base (s : Cpu) : (state7 s).regs.rcx = s.rip + 56 := by
  change ((((((s.rip + 7) + 7) + 2) + 3) + 4) + 4) + 29 = _
  simp only [BitVec.add_assoc]
  rfl

private theorem loadLow (s : Cpu) :
    (effect 7 s).regs.r8 = s.mem.readSize .q (s.regs.rcx + s.regs.rax) := rfl

private theorem loadHigh (s : Cpu) :
    (effect 8 s).regs.r9 = s.mem.readSize .q (s.regs.rcx + s.regs.rax + 8) := rfl

private theorem loadKeeps (s : Cpu) :
    (effect 7 s).mem = s.mem ∧ (effect 7 s).regs.rcx = s.regs.rcx ∧
      (effect 7 s).regs.rax = s.regs.rax := ⟨rfl, rfl, rfl⟩

private theorem storeLow (s : Cpu) :
    (effect 9 s).mem = s.mem.writeSize .q (output s) s.regs.r8 := rfl

private theorem storeHigh (s : Cpu) :
    (effect 10 s).mem = s.mem.writeSize .q (output s + 8) s.regs.r9 := rfl

private theorem highKeeps (s : Cpu) :
    (effect 8 s).regs.r8 = s.regs.r8 ∧ (effect 8 s).mem = s.mem ∧
      output (effect 8 s) = output s := ⟨rfl, rfl, rfl⟩

private theorem firstStoreKeeps (s : Cpu) :
    output (effect 9 s) = output s ∧ (effect 9 s).regs.r9 = s.regs.r9 := ⟨rfl, rfl⟩

theorem literal_words (base : Val) (s : Cpu) (entry : Entry base s) :
    (state8 s).regs.r8 = (result s).1 ∧ (state9 s).regs.r9 = (result s).2 := by
  have scaled : (state7 s).regs.rax = BitVec.ofNat 64 (16 * row (chosen s)) :=
    index_scaled s entry.inputs
  have addr : (state7 s).regs.rcx + (state7 s).regs.rax = literal base (chosen s) := by
    rw [literal_base, scaled, entry.pc]
    rfl
  have mem : (state7 s).mem = s.mem := rfl
  constructor
  · unfold state8
    rw [loadLow, addr, mem]
    exact (entry.literals (chosen s)).1
  · unfold state9
    rw [loadHigh]
    have keep := loadKeeps (state7 s)
    rw [show state8 s = effect 7 (state7 s) from rfl, keep.1, keep.2.1, keep.2.2, addr, mem]
    exact (entry.literals (chosen s)).2

theorem memory10 (base : Val) (s : Cpu) (entry : Entry base s) :
    (state10 s).mem = s.mem.writeSize .q (output s) (result s).1 := by
  unfold state10
  rw [storeLow, show (state9 s).regs.r8 = (state8 s).regs.r8 from (highKeeps (state8 s)).1,
    (literal_words base s entry).1]
  rw [show (state9 s).mem = (state8 s).mem from (highKeeps (state8 s)).2.1,
    show output (state9 s) = output (state8 s) from (highKeeps (state8 s)).2.2]
  have m : (state8 s).mem = s.mem := (loadKeeps (state7 s)).1.trans (by rfl)
  rw [m, show output (state8 s) = output s from rfl]

theorem memory11 (base : Val) (s : Cpu) (entry : Entry base s) :
    (state11 s).mem = referenceMemory s := by
  unfold state11 referenceMemory
  rw [storeHigh, memory10 base s entry]
  have keep := firstStoreKeeps (state9 s)
  rw [show state10 s = effect 9 (state9 s) from rfl, keep.1, keep.2,
    (literal_words base s entry).2, show output (state9 s) = output s from rfl]

set_option linter.unusedSimpArgs false in
private theorem preserve_byte (s : Cpu) (value : Val) (slot width : Nat) (a : Val)
    (inside : ∀ j < 8, slot + j < width)
    (disjoint : ¬ InBytes a (output s) width) (m : Mem) :
    (m.writeSize .q (output s + BitVec.ofNat 64 slot) value).read a = m.read a := by
  apply writeN_outside
  intro j hj hit
  exact disjoint ⟨⟨slot + j, inside j hj⟩, by
    rw [hit, BitVec.add_assoc, BitVec.ofNat_add]⟩

theorem preserve_frame (s : Cpu) (a : Val) (apart : ¬ InBytes a (output s) outputBytes) :
    (referenceMemory s).read a = s.mem.read a := by
  unfold referenceMemory
  rw [show (8 : Val) = BitVec.ofNat 64 8 from rfl]
  rw [preserve_byte s _ 8 16 a (by omega) apart]
  have first := preserve_byte s (result s).1 0 16 a (by omega) apart s.mem
  simpa using first

private theorem code_after {base : Val} {s : Cpu} (entry : Entry base s) (m : Mem)
    (apart : ∀ a, ¬ InBytes a (output s) outputBytes → m.read a = s.mem.read a) :
    ImageLoaded base m := by
  unfold ImageLoaded memoryImage
  rw [← entry.loaded]
  apply List.map_congr_left
  intro i member
  rw [apart]
  rintro ⟨j, equal⟩
  exact (entry.outputOwned j).1 ⟨⟨i, by have h := List.mem_range.mp member; exact Nat.lt_trans h (by simp [memoryImage]; decide +kernel)⟩, equal.symm⟩

private theorem loadReturn (base : Val) (s : Cpu) (entry : Entry base s) :
    (referenceMemory s).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply may_readN
  intro i hi
  apply preserve_frame
  rintro ⟨j, equal⟩
  exact (entry.outputOwned j).2.2.2 ⟨⟨i, hi⟩, equal.symm⟩

private theorem loaded10 (base : Val) (s : Cpu) (entry : Entry base s) :
    ImageLoaded base (state10 s).mem := by
  rw [memory10 base s entry]
  apply code_after entry
  intro a apart
  simpa using preserve_byte s (result s).1 0 16 a (by omega) apart s.mem

private theorem loaded11 (base : Val) (s : Cpu) (entry : Entry base s) :
    ImageLoaded base (state11 s).mem := by
  rw [memory11 base s entry]
  exact code_after entry _ (preserve_frame s)

private theorem loaded12 (base : Val) (s : Cpu) (entry : Entry base s) :
    ImageLoaded base (state12 s).mem := loaded11 base s entry

private theorem return_ready (base : Val) (s : Cpu) (entry : Entry base s) :
    (state12 s).mem.readSize .q (state12 s).regs.rsp = s.mem.readSize .q s.regs.rsp := by
  have sameMem : (state12 s).mem = (state11 s).mem := rfl
  have sameSp : (state12 s).regs.rsp = s.regs.rsp := rfl
  rw [sameSp, sameMem, memory11 base s entry, loadReturn base s entry]

private theorem statePC7 (s : Cpu) : (state7 s).rip = s.rip + 34 := by
  change (((((((s.rip + 7) + 7) + 2) + 3) + 4) + 4) + 7) = _
  simp only [BitVec.add_assoc]
  rfl

private theorem literal_address (base : Val) (s : Cpu) (entry : Entry base s) :
    (state7 s).regs.rcx + (state7 s).regs.rax = literal base (chosen s) := by
  have scaled : (state7 s).regs.rax = BitVec.ofNat 64 (16 * row (chosen s)) :=
    index_scaled s entry.inputs
  rw [literal_base, scaled, entry.pc]
  rfl

private theorem pc0 (base : Val) (s : Cpu) (entry : Entry base s) :
    s.rip = base + 0 := by
  change s.rip = _
  rw [entry.pc]
  simp

private theorem pc1 (base : Val) (s : Cpu) (entry : Entry base s) :
    (state1 s).rip = base + 7 := by
  change (s.rip + 7) = _
  rw [entry.pc] <;> rfl

private theorem pc2 (base : Val) (s : Cpu) (entry : Entry base s) :
    (state2 s).rip = base + 14 := by
  change ((s.rip + 7) + 7) = _
  rw [entry.pc]
  simp only [BitVec.add_assoc]
  rfl

private theorem pc3 (base : Val) (s : Cpu) (entry : Entry base s) :
    (state3 s).rip = base + 16 := by
  change (((s.rip + 7) + 7) + 2) = _
  rw [entry.pc]
  simp only [BitVec.add_assoc]
  rfl

private theorem pc4 (base : Val) (s : Cpu) (entry : Entry base s) :
    (state4 s).rip = base + 19 := by
  change ((((s.rip + 7) + 7) + 2) + 3) = _
  rw [entry.pc]
  simp only [BitVec.add_assoc]
  rfl

private theorem pc5 (base : Val) (s : Cpu) (entry : Entry base s) :
    (state5 s).rip = base + 23 := by
  change (((((s.rip + 7) + 7) + 2) + 3) + 4) = _
  rw [entry.pc]
  simp only [BitVec.add_assoc]
  rfl

private theorem pc6 (base : Val) (s : Cpu) (entry : Entry base s) :
    (state6 s).rip = base + 27 := by
  change ((((((s.rip + 7) + 7) + 2) + 3) + 4) + 4) = _
  rw [entry.pc]
  simp only [BitVec.add_assoc]
  rfl

private theorem pc7 (base : Val) (s : Cpu) (entry : Entry base s) :
    (state7 s).rip = base + 34 := by
  change (state7 s).rip = _
  rw [statePC7, entry.pc] <;> rfl

private theorem pc8 (base : Val) (s : Cpu) (entry : Entry base s) :
    (state8 s).rip = base + 38 := by
  change ((state7 s).rip + 4) = _
  rw [statePC7, entry.pc]
  simp only [BitVec.add_assoc]
  rfl

private theorem pc9 (base : Val) (s : Cpu) (entry : Entry base s) :
    (state9 s).rip = base + 43 := by
  change (((state7 s).rip + 4) + 5) = _
  rw [statePC7, entry.pc]
  simp only [BitVec.add_assoc]
  rfl

private theorem pc10 (base : Val) (s : Cpu) (entry : Entry base s) :
    (state10 s).rip = base + 46 := by
  change ((((state7 s).rip + 4) + 5) + 3) = _
  rw [statePC7, entry.pc]
  simp only [BitVec.add_assoc]
  rfl

private theorem pc11 (base : Val) (s : Cpu) (entry : Entry base s) :
    (state11 s).rip = base + 50 := by
  change (((((state7 s).rip + 4) + 5) + 3) + 4) = _
  rw [statePC7, entry.pc]
  simp only [BitVec.add_assoc]
  rfl

private theorem pc12 (base : Val) (s : Cpu) (entry : Entry base s) :
    (state12 s).rip = base + 52 := by
  change ((((((state7 s).rip + 4) + 5) + 3) + 4) + 2) = _
  rw [statePC7, entry.pc]
  simp only [BitVec.add_assoc]
  rfl

set_option linter.unusedSimpArgs false in
private theorem observation0 (base : Val) (s : Cpu) (entry : Entry base s) :
    observation s instructions[0]! = eventAt base s 0 := by
  change observation s ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 640}), 7⟩ = _
  unfold observation eventAt
  rw [pc0 base s entry]
  simp [YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
    Ea.addr, Ea.offset, Regs.get, config, input, offsets]

set_option linter.unusedSimpArgs false in
private theorem observation1 (base : Val) (s : Cpu) (entry : Entry base s) :
    observation (state1 s) instructions[1]! = eventAt base s 1 := by
  change observation (state1 s) ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := 688}), 7⟩ = _
  unfold observation eventAt
  rw [pc1 base s entry]
  simp [YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
    Ea.addr, Ea.offset, Regs.get, config, input, offsets]
  <;> rfl

set_option linter.unusedSimpArgs false in
private theorem observation2 (base : Val) (s : Cpu) (entry : Entry base s) :
    observation (state2 s) instructions[2]! = eventAt base s 2 := by
  unfold observation eventAt
  rw [pc2 base s entry]
  simp only [instructions, sites, List.map_cons, List.map_nil, Prod.snd, List.getElem!_cons_zero,
    List.getElem!_cons_succ]
  simp only [YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
    Ea.addr, Ea.offset, Scale.toVal, Regs.get, BitVec.mul_one, BitVec.add_zero, BitVec.zero_add,
    Bool.false_eq_true, if_false, List.nil_append, List.append_nil, Size.bytes]
  rfl

set_option linter.unusedSimpArgs false in
private theorem observation3 (base : Val) (s : Cpu) (entry : Entry base s) :
    observation (state3 s) instructions[3]! = eventAt base s 3 := by
  change observation (state3 s) ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ = _
  unfold observation eventAt
  rw [pc3 base s entry]
  simp [YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
    Ea.addr, Ea.offset, Regs.get, config, input, offsets]
  <;> rfl

set_option linter.unusedSimpArgs false in
private theorem observation4 (base : Val) (s : Cpu) (entry : Entry base s) :
    observation (state4 s) instructions[4]! = eventAt base s 4 := by
  unfold observation eventAt
  rw [pc4 base s entry]
  simp only [instructions, sites, List.map_cons, List.map_nil, Prod.snd, List.getElem!_cons_zero,
    List.getElem!_cons_succ]
  simp only [YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
    Ea.addr, Ea.offset, Scale.toVal, Regs.get, BitVec.mul_one, BitVec.add_zero, BitVec.zero_add,
    Bool.false_eq_true, if_false, List.nil_append, List.append_nil, Size.bytes]
  rfl

set_option linter.unusedSimpArgs false in
private theorem observation5 (base : Val) (s : Cpu) (entry : Entry base s) :
    observation (state5 s) instructions[5]! = eventAt base s 5 := by
  unfold observation eventAt
  rw [pc5 base s entry]
  simp only [instructions, sites, List.map_cons, List.map_nil, Prod.snd, List.getElem!_cons_zero,
    List.getElem!_cons_succ]
  simp only [YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
    Ea.addr, Ea.offset, Scale.toVal, Regs.get, BitVec.mul_one, BitVec.add_zero, BitVec.zero_add,
    Bool.false_eq_true, if_false, List.nil_append, List.append_nil, Size.bytes]
  rfl

set_option linter.unusedSimpArgs false in
private theorem observation6 (base : Val) (s : Cpu) (entry : Entry base s) :
    observation (state6 s) instructions[6]! = eventAt base s 6 := by
  unfold observation eventAt
  rw [pc6 base s entry]
  simp only [instructions, sites, List.map_cons, List.map_nil, Prod.snd, List.getElem!_cons_zero,
    List.getElem!_cons_succ]
  simp only [YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
    Ea.addr, Ea.offset, Scale.toVal, Regs.get, BitVec.mul_one, BitVec.add_zero, BitVec.zero_add,
    Bool.false_eq_true, if_false, List.nil_append, List.append_nil, Size.bytes]
  rfl

set_option linter.unusedSimpArgs false in
private theorem observation7 (base : Val) (s : Cpu) (entry : Entry base s) :
    observation (state7 s) instructions[7]! = eventAt base s 7 := by
  unfold observation eventAt
  rw [pc7 base s entry]
  simp only [instructions, sites, List.map_cons, List.map_nil, Prod.snd, List.getElem!_cons_zero,
    List.getElem!_cons_succ]
  simp [YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
    Ea.addr, Ea.offset, Scale.toVal, Regs.get, BitVec.mul_one, BitVec.add_zero, BitVec.zero_add,
    Bool.false_eq_true, if_false, List.nil_append, List.append_nil, Size.bytes, offsets, output]
  rw [literal_address base s entry] <;> rfl

set_option linter.unusedSimpArgs false in
private theorem observation8 (base : Val) (s : Cpu) (entry : Entry base s) :
    observation (state8 s) instructions[8]! = eventAt base s 8 := by
  unfold observation eventAt
  rw [pc8 base s entry]
  simp only [instructions, sites, List.map_cons, List.map_nil, Prod.snd, List.getElem!_cons_zero,
    List.getElem!_cons_succ]
  simp [YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
    Ea.addr, Ea.offset, Scale.toVal, Regs.get, BitVec.mul_one, BitVec.add_zero, BitVec.zero_add,
    Bool.false_eq_true, if_false, List.nil_append, List.append_nil, Size.bytes, offsets, output]
  have keeps := loadKeeps (state7 s)
  rw [show state8 s = effect 7 (state7 s) from rfl, keeps.2.1, keeps.2.2,
    literal_address base s entry] <;> rfl

set_option linter.unusedSimpArgs false in
private theorem observation9 (base : Val) (s : Cpu) (entry : Entry base s) :
    observation (state9 s) instructions[9]! = eventAt base s 9 := by
  unfold observation eventAt
  rw [pc9 base s entry]
  simp only [instructions, sites, List.map_cons, List.map_nil, Prod.snd, List.getElem!_cons_zero,
    List.getElem!_cons_succ]
  simp [YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
    Ea.addr, Ea.offset, Scale.toVal, Regs.get, BitVec.mul_one, BitVec.add_zero, BitVec.zero_add,
    Bool.false_eq_true, if_false, List.nil_append, List.append_nil, Size.bytes, offsets, output]
  <;> rfl

set_option linter.unusedSimpArgs false in
private theorem observation10 (base : Val) (s : Cpu) (entry : Entry base s) :
    observation (state10 s) instructions[10]! = eventAt base s 10 := by
  unfold observation eventAt
  rw [pc10 base s entry]
  simp only [instructions, sites, List.map_cons, List.map_nil, Prod.snd, List.getElem!_cons_zero,
    List.getElem!_cons_succ]
  simp [YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
    Ea.addr, Ea.offset, Scale.toVal, Regs.get, BitVec.mul_one, BitVec.add_zero, BitVec.zero_add,
    Bool.false_eq_true, if_false, List.nil_append, List.append_nil, Size.bytes, offsets, output]
  <;> rfl

set_option linter.unusedSimpArgs false in
private theorem observation11 (base : Val) (s : Cpu) (entry : Entry base s) :
    observation (state11 s) instructions[11]! = eventAt base s 11 := by
  unfold observation eventAt
  rw [pc11 base s entry]
  simp only [instructions, sites, List.map_cons, List.map_nil, Prod.snd, List.getElem!_cons_zero,
    List.getElem!_cons_succ]
  simp only [YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
    Ea.addr, Ea.offset, Scale.toVal, Regs.get, BitVec.mul_one, BitVec.add_zero, BitVec.zero_add,
    Bool.false_eq_true, if_false, List.nil_append, List.append_nil, Size.bytes]
  rfl

set_option linter.unusedSimpArgs false in
private theorem observation12 (base : Val) (s : Cpu) (entry : Entry base s) :
    observation (state12 s) instructions[12]! = eventAt base s 12 := by
  unfold observation eventAt
  rw [pc12 base s entry]
  simp only [instructions, sites, List.map_cons, List.map_nil, Prod.snd, List.getElem!_cons_zero,
    List.getElem!_cons_succ]
  simp only [YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
    Ea.addr, Ea.offset, Scale.toVal, Regs.get, BitVec.mul_one, BitVec.add_zero, BitVec.zero_add,
    Bool.false_eq_true, if_false, List.nil_append, List.append_nil, Size.bytes]
  rfl

theorem Retires.runs {base : Val} {s t : Cpu} {trace : List Event}
    (retired : Retires base trace s t) : Runs base trace.length s t := by
  induction retired with
  | done => exact .refl _
  | next head _ tail =>
    cases head with
    | exec _ live fetched => exact .step live fetched tail

theorem runs_deterministic {base : Val} {n : Nat} {s left right : Cpu}
    (first : Runs base n s left) (second : Runs base n s right) : left = right := by
  induction first generalizing right with
  | refl => cases second; rfl
  | step _ fetched _ suffix =>
    cases second with
    | step _ other rest =>
      rw [fetched] at other
      cases other
      exact suffix rest

theorem observed_step {base : Val} {s t : Cpu} {i : Fin 13} {event : Event}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val])
    (next : step instructions[i.val]! s = t)
    (observed : observation s instructions[i.val]! = event) :
    ObservedStep base s t event := by
  have bound : i.val < instructions.length := i.isLt
  rw [← next, ← observed]
  simp only [getElem!_pos instructions i.val bound]
  exact .exec ⟨i.val, bound⟩ live (by
    simpa only [getElem!_pos instructions i.val bound] using fetch_site base s i.val i.isLt loaded pc)

set_option maxHeartbeats 1600000 in
theorem retires (base : Val) (s : Cpu) (entry : Entry base s) :
    Retires base (callTrace base s) s (state13 s) := by
  have step0 : ObservedStep base s (state1 s) (eventAt base s 0) :=
    observed_step (i := (0 : Fin 13)) (entry.loaded) entry.running
      (pc0 base s entry) (step_zero s entry.running) (observation0 base s entry)
  have step1 : ObservedStep base (state1 s) (state2 s) (eventAt base s 1) :=
    observed_step (i := (1 : Fin 13)) (entry.loaded) entry.running
      (pc1 base s entry) (step_one (state1 s) entry.running) (observation1 base s entry)
  have step2 : ObservedStep base (state2 s) (state3 s) (eventAt base s 2) :=
    observed_step (i := (2 : Fin 13)) (entry.loaded) entry.running
      (pc2 base s entry) (step_two (state2 s) entry.running) (observation2 base s entry)
  have step3 : ObservedStep base (state3 s) (state4 s) (eventAt base s 3) :=
    observed_step (i := (3 : Fin 13)) (entry.loaded) entry.running
      (pc3 base s entry) (step_three (state3 s) entry.running) (observation3 base s entry)
  have step4 : ObservedStep base (state4 s) (state5 s) (eventAt base s 4) :=
    observed_step (i := (4 : Fin 13)) (entry.loaded) entry.running
      (pc4 base s entry) (step_four (state4 s) entry.running) (observation4 base s entry)
  have step5 : ObservedStep base (state5 s) (state6 s) (eventAt base s 5) :=
    observed_step (i := (5 : Fin 13)) (entry.loaded) entry.running
      (pc5 base s entry) (step_five (state5 s) entry.running) (observation5 base s entry)
  have step6 : ObservedStep base (state6 s) (state7 s) (eventAt base s 6) :=
    observed_step (i := (6 : Fin 13)) (entry.loaded) entry.running
      (pc6 base s entry) (step_six (state6 s) entry.running) (observation6 base s entry)
  have step7 : ObservedStep base (state7 s) (state8 s) (eventAt base s 7) :=
    observed_step (i := (7 : Fin 13)) (entry.loaded) entry.running
      (pc7 base s entry) (step_seven (state7 s) entry.running) (observation7 base s entry)
  have step8 : ObservedStep base (state8 s) (state9 s) (eventAt base s 8) :=
    observed_step (i := (8 : Fin 13)) (entry.loaded) entry.running
      (pc8 base s entry) (step_eight (state8 s) entry.running) (observation8 base s entry)
  have step9 : ObservedStep base (state9 s) (state10 s) (eventAt base s 9) :=
    observed_step (i := (9 : Fin 13)) (entry.loaded) entry.running
      (pc9 base s entry) (step_nine (state9 s) entry.running) (observation9 base s entry)
  have step10 : ObservedStep base (state10 s) (state11 s) (eventAt base s 10) :=
    observed_step (i := (10 : Fin 13)) (loaded10 base s entry) entry.running
      (pc10 base s entry) (step_ten (state10 s) entry.running) (observation10 base s entry)
  have step11 : ObservedStep base (state11 s) (state12 s) (eventAt base s 11) :=
    observed_step (i := (11 : Fin 13)) (loaded11 base s entry) entry.running
      (pc11 base s entry) (step_eleven (state11 s) entry.running) (observation11 base s entry)
  have step12 : ObservedStep base (state12 s) (state13 s) (eventAt base s 12) :=
    observed_step (i := (12 : Fin 13)) (loaded12 base s entry) entry.running
      (pc12 base s entry) (step_twelve (state12 s) entry.running
        (by rw [return_ready base s entry]; exact entry.returnCanonical)) (observation12 base s entry)
  change Retires base [eventAt base s 0, eventAt base s 1, eventAt base s 2, eventAt base s 3, eventAt base s 4, eventAt base s 5, eventAt base s 6, eventAt base s 7, eventAt base s 8, eventAt base s 9, eventAt base s 10, eventAt base s 11, eventAt base s 12] s (state13 s)
  exact .next step0 (.next step1 (.next step2 (.next step3 (.next step4 (.next step5 (.next step6 (.next step7 (.next step8 (.next step9 (.next step10 (.next step11 (.next step12 (.done _)))))))))))))

private theorem return_mem (s : Cpu) : (effect 12 s).mem = s.mem := rfl

private theorem clear_mem (s : Cpu) : (effect 11 s).mem = s.mem := rfl

theorem finalMemory (base : Val) (s : Cpu) (entry : Entry base s) :
    (state13 s).mem = referenceMemory s := by
  calc
    (state13 s).mem = (state12 s).mem := return_mem (state12 s)
    _ = (state11 s).mem := clear_mem (state11 s)
    _ = referenceMemory s := memory11 base s entry

theorem finalPC (base : Val) (s : Cpu) (entry : Entry base s) :
    (state13 s).rip = s.mem.readSize .q s.regs.rsp := return_ready base s entry

theorem finalStack (s : Cpu) : (state13 s).regs.rsp = s.regs.rsp + 8 := rfl

theorem statusZero (s : Cpu) : (state13 s).regs.rax = 0 := rfl

theorem finalRunning (s : Cpu) : (state13 s).ms = s.ms := rfl

end Libp2p.GsProposal.X86_64
