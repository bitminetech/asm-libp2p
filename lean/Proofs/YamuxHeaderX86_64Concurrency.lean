import Proofs.YamuxHeaderX86_64Live
import Proofs.VarintLengthX86_64Concurrency

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

namespace Libp2p.YamuxHeader.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ReadEq RelatedPatch readEq_patch write_commute writeN_commute may_readN StateEq applyStateWrites)

/-- Reuse the shared x86 byte-observational memory relation. -/
theorem yamux_peer_write_commutes {m m' : Mem} {a : Val} {b : BitVec 8}
    (same : ReadEq m' (m.write a b)) (p v : Val) (n : Nat)
    (away : ∀ i < n, a ≠ p + BitVec.ofNat 64 i) :
    ReadEq (m'.writeN p v n) ((m.writeN p v n).write a b) :=
  writeN_commute same p v n away

theorem load_r9_mem_change (s : Cpu) (m : Mem) (running : s.ms = none)
    (input : m.readSize .q s.regs.rdi = s.mem.readSize .q s.regs.rdi) :
    step ⟨.mov .q (.reg .r9) (.mem {base := some .rdi}), 3⟩ {s with mem := m} =
      {step ⟨.mov .q (.reg .r9) (.mem {base := some .rdi}), 3⟩ s with mem := m} := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Ea.addr, Ea.offset,
    Value.writeView, input]

theorem load_r10_mem_change (s : Cpu) (m : Mem) (running : s.ms = none)
    (input : m.readSize .q s.regs.rsi = s.mem.readSize .q s.regs.rsi) :
    step ⟨.mov .q (.reg .r10) (.mem {base := some .rsi}), 3⟩ {s with mem := m} =
      {step ⟨.mov .q (.reg .r10) (.mem {base := some .rsi}), 3⟩ s with mem := m} := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Ea.addr, Ea.offset,
    Value.writeView, input]

theorem load_r11_mem_change (s : Cpu) (m : Mem) (running : s.ms = none)
    (input : m.readSize .q s.regs.rdx = s.mem.readSize .q s.regs.rdx) :
    step ⟨.mov .q (.reg .r11) (.mem {base := some .rdx}), 3⟩ {s with mem := m} =
      {step ⟨.mov .q (.reg .r11) (.mem {base := some .rdx}), 3⟩ s with mem := m} := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Ea.addr, Ea.offset,
    Value.writeView, input]

theorem load_rcx_mem_change (s : Cpu) (m : Mem) (running : s.ms = none)
    (input : m.readSize .q s.regs.rcx = s.mem.readSize .q s.regs.rcx) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx}), 3⟩ {s with mem := m} =
      {step ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx}), 3⟩ s with mem := m} := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Ea.addr, Ea.offset,
    Value.writeView, input]

theorem load_r9_peer {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none)
    (away : ∀ i, i < 8 → s.regs.rdi + BitVec.ofNat 64 i ≠ a) :
    RelatedPatch (step ⟨.mov .q (.reg .r9) (.mem {base := some .rdi}), 3⟩ s) (step ⟨.mov .q (.reg .r9) (.mem {base := some .rdi}), 3⟩ t) a b := by
  let m := t.mem
  have clean : t = {s with mem := m} := related.1
  have memory : ReadEq m (s.mem.write a b) := related.2
  rw [clean]
  have input : m.readSize .q s.regs.rdi = s.mem.readSize .q s.regs.rdi := by
    apply may_readN
    intro i hi
    rw [memory, Mem.read_write_ne _ _ _ _ (away i hi)]
  rw [load_r9_mem_change s m running input]
  have same := load_r9_effect s running
  exact ⟨rfl, by change ReadEq m ((step ⟨.mov .q (.reg .r9) (.mem {base := some .rdi}), 3⟩ s).mem.write a b); rw [same.2.2.1]; exact memory⟩

theorem load_r10_peer {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none)
    (away : ∀ i, i < 8 → s.regs.rsi + BitVec.ofNat 64 i ≠ a) :
    RelatedPatch (step ⟨.mov .q (.reg .r10) (.mem {base := some .rsi}), 3⟩ s) (step ⟨.mov .q (.reg .r10) (.mem {base := some .rsi}), 3⟩ t) a b := by
  let m := t.mem
  have clean : t = {s with mem := m} := related.1
  have memory : ReadEq m (s.mem.write a b) := related.2
  rw [clean]
  have input : m.readSize .q s.regs.rsi = s.mem.readSize .q s.regs.rsi := by
    apply may_readN
    intro i hi
    rw [memory, Mem.read_write_ne _ _ _ _ (away i hi)]
  rw [load_r10_mem_change s m running input]
  have same := load_r10_effect s running
  exact ⟨rfl, by change ReadEq m ((step ⟨.mov .q (.reg .r10) (.mem {base := some .rsi}), 3⟩ s).mem.write a b); rw [same.2.2.1]; exact memory⟩

theorem load_r11_peer {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none)
    (away : ∀ i, i < 8 → s.regs.rdx + BitVec.ofNat 64 i ≠ a) :
    RelatedPatch (step ⟨.mov .q (.reg .r11) (.mem {base := some .rdx}), 3⟩ s) (step ⟨.mov .q (.reg .r11) (.mem {base := some .rdx}), 3⟩ t) a b := by
  let m := t.mem
  have clean : t = {s with mem := m} := related.1
  have memory : ReadEq m (s.mem.write a b) := related.2
  rw [clean]
  have input : m.readSize .q s.regs.rdx = s.mem.readSize .q s.regs.rdx := by
    apply may_readN
    intro i hi
    rw [memory, Mem.read_write_ne _ _ _ _ (away i hi)]
  rw [load_r11_mem_change s m running input]
  have same := load_r11_effect s running
  exact ⟨rfl, by change ReadEq m ((step ⟨.mov .q (.reg .r11) (.mem {base := some .rdx}), 3⟩ s).mem.write a b); rw [same.2.2.1]; exact memory⟩

theorem load_rcx_peer {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none)
    (away : ∀ i, i < 8 → s.regs.rcx + BitVec.ofNat 64 i ≠ a) :
    RelatedPatch (step ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx}), 3⟩ s) (step ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx}), 3⟩ t) a b := by
  let m := t.mem
  have clean : t = {s with mem := m} := related.1
  have memory : ReadEq m (s.mem.write a b) := related.2
  rw [clean]
  have input : m.readSize .q s.regs.rcx = s.mem.readSize .q s.regs.rcx := by
    apply may_readN
    intro i hi
    rw [memory, Mem.read_write_ne _ _ _ _ (away i hi)]
  rw [load_rcx_mem_change s m running input]
  have same := load_rcx_effect s running
  exact ⟨rfl, by change ReadEq m ((step ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx}), 3⟩ s).mem.write a b); rw [same.2.2.1]; exact memory⟩

theorem store_version_mem_change (s : Cpu) (m : Mem) (running : s.ms = none) :
    step ⟨.mov .b (.mem {base := some .r8}) (.imm 0), 4⟩ {s with mem := m} =
      {step ⟨.mov .b (.mem {base := some .r8}) (.imm 0), 4⟩ s with mem := m.writeSize .b s.regs.r8 (0)} := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask]

theorem store_type_mem_change (s : Cpu) (m : Mem) (running : s.ms = none) :
    step ⟨.mov .b (.mem {base := some .r8, disp := 1}) (.reg .r9), 4⟩ {s with mem := m} =
      {step ⟨.mov .b (.mem {base := some .r8, disp := 1}) (.reg .r9), 4⟩ s with mem := m.writeSize .b (s.regs.r8 + 1) (Value.trunc .b s.regs.r9)} := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask]

theorem store_flags_mem_change (s : Cpu) (m : Mem) (running : s.ms = none) :
    step ⟨.mov .w (.mem {base := some .r8, disp := 2}) (.reg .r10), 5⟩ {s with mem := m} =
      {step ⟨.mov .w (.mem {base := some .r8, disp := 2}) (.reg .r10), 5⟩ s with mem := m.writeSize .w (s.regs.r8 + 2) (Value.trunc .w s.regs.r10)} := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask]

theorem store_id_mem_change (s : Cpu) (m : Mem) (running : s.ms = none) :
    step ⟨.mov .d (.mem {base := some .r8, disp := 4}) (.reg .r11), 4⟩ {s with mem := m} =
      {step ⟨.mov .d (.mem {base := some .r8, disp := 4}) (.reg .r11), 4⟩ s with mem := m.writeSize .d (s.regs.r8 + 4) (Value.trunc .d s.regs.r11)} := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask]

theorem store_length_mem_change (s : Cpu) (m : Mem) (running : s.ms = none) :
    step ⟨.mov .d (.mem {base := some .r8, disp := 8}) (.reg .rcx), 4⟩ {s with mem := m} =
      {step ⟨.mov .d (.mem {base := some .r8, disp := 8}) (.reg .rcx), 4⟩ s with mem := m.writeSize .d (s.regs.r8 + 8) (Value.trunc .d s.regs.rcx)} := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask]

theorem store_version_peer {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none)
    (away : ∀ i, i < 1 → a ≠ s.regs.r8 + BitVec.ofNat 64 i) :
    RelatedPatch (step ⟨.mov .b (.mem {base := some .r8}) (.imm 0), 4⟩ s) (step ⟨.mov .b (.mem {base := some .r8}) (.imm 0), 4⟩ t) a b := by
  let m := t.mem
  have clean : t = {s with mem := m} := related.1
  have memory : ReadEq m (s.mem.write a b) := related.2
  rw [clean, store_version_mem_change s m running]
  have effect := (store_version_effect s running).1
  refine ⟨rfl, ?_⟩
  change ReadEq (m.writeSize .b s.regs.r8 (0)) ((step ⟨.mov .b (.mem {base := some .r8}) (.imm 0), 4⟩ s).mem.write a b)
  rw [effect]
  simpa only [Mem.writeSize, Size.bytes] using writeN_commute memory s.regs.r8 (0) 1 away

theorem store_type_peer {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none)
    (away : ∀ i, i < 1 → a ≠ (s.regs.r8 + 1) + BitVec.ofNat 64 i) :
    RelatedPatch (step ⟨.mov .b (.mem {base := some .r8, disp := 1}) (.reg .r9), 4⟩ s) (step ⟨.mov .b (.mem {base := some .r8, disp := 1}) (.reg .r9), 4⟩ t) a b := by
  let m := t.mem
  have clean : t = {s with mem := m} := related.1
  have memory : ReadEq m (s.mem.write a b) := related.2
  rw [clean, store_type_mem_change s m running]
  have effect := (store_type_effect s running).1
  refine ⟨rfl, ?_⟩
  change ReadEq (m.writeSize .b (s.regs.r8 + 1) (Value.trunc .b s.regs.r9)) ((step ⟨.mov .b (.mem {base := some .r8, disp := 1}) (.reg .r9), 4⟩ s).mem.write a b)
  rw [effect]
  simpa only [Mem.writeSize, Size.bytes] using writeN_commute memory (s.regs.r8 + 1) (Value.trunc .b s.regs.r9) 1 away

theorem store_flags_peer {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none)
    (away : ∀ i, i < 2 → a ≠ (s.regs.r8 + 2) + BitVec.ofNat 64 i) :
    RelatedPatch (step ⟨.mov .w (.mem {base := some .r8, disp := 2}) (.reg .r10), 5⟩ s) (step ⟨.mov .w (.mem {base := some .r8, disp := 2}) (.reg .r10), 5⟩ t) a b := by
  let m := t.mem
  have clean : t = {s with mem := m} := related.1
  have memory : ReadEq m (s.mem.write a b) := related.2
  rw [clean, store_flags_mem_change s m running]
  have effect := (store_flags_effect s running).1
  refine ⟨rfl, ?_⟩
  change ReadEq (m.writeSize .w (s.regs.r8 + 2) (Value.trunc .w s.regs.r10)) ((step ⟨.mov .w (.mem {base := some .r8, disp := 2}) (.reg .r10), 5⟩ s).mem.write a b)
  rw [effect]
  simpa only [Mem.writeSize, Size.bytes] using writeN_commute memory (s.regs.r8 + 2) (Value.trunc .w s.regs.r10) 2 away

theorem store_id_peer {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none)
    (away : ∀ i, i < 4 → a ≠ (s.regs.r8 + 4) + BitVec.ofNat 64 i) :
    RelatedPatch (step ⟨.mov .d (.mem {base := some .r8, disp := 4}) (.reg .r11), 4⟩ s) (step ⟨.mov .d (.mem {base := some .r8, disp := 4}) (.reg .r11), 4⟩ t) a b := by
  let m := t.mem
  have clean : t = {s with mem := m} := related.1
  have memory : ReadEq m (s.mem.write a b) := related.2
  rw [clean, store_id_mem_change s m running]
  have effect := (store_id_effect s running).1
  refine ⟨rfl, ?_⟩
  change ReadEq (m.writeSize .d (s.regs.r8 + 4) (Value.trunc .d s.regs.r11)) ((step ⟨.mov .d (.mem {base := some .r8, disp := 4}) (.reg .r11), 4⟩ s).mem.write a b)
  rw [effect]
  simpa only [Mem.writeSize, Size.bytes] using writeN_commute memory (s.regs.r8 + 4) (Value.trunc .d s.regs.r11) 4 away

theorem store_length_peer {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none)
    (away : ∀ i, i < 4 → a ≠ (s.regs.r8 + 8) + BitVec.ofNat 64 i) :
    RelatedPatch (step ⟨.mov .d (.mem {base := some .r8, disp := 8}) (.reg .rcx), 4⟩ s) (step ⟨.mov .d (.mem {base := some .r8, disp := 8}) (.reg .rcx), 4⟩ t) a b := by
  let m := t.mem
  have clean : t = {s with mem := m} := related.1
  have memory : ReadEq m (s.mem.write a b) := related.2
  rw [clean, store_length_mem_change s m running]
  have effect := (store_length_effect s running).1
  refine ⟨rfl, ?_⟩
  change ReadEq (m.writeSize .d (s.regs.r8 + 8) (Value.trunc .d s.regs.rcx)) ((step ⟨.mov .d (.mem {base := some .r8, disp := 8}) (.reg .rcx), 4⟩ s).mem.write a b)
  rw [effect]
  simpa only [Mem.writeSize, Size.bytes] using writeN_commute memory (s.regs.r8 + 8) (Value.trunc .d s.regs.rcx) 4 away

theorem rotate_mem_change (s : Cpu) (m : Mem) (running : s.ms = none) :
    step ⟨.rot .rol .w (.reg .r10) (.imm8 8), 5⟩ {s with mem := m} = {step ⟨.rot .rol .w (.reg .r10) (.imm8 8), 5⟩ s with mem := m} := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Cpu.setRipChecked, Cpu.halt, Ea.offset]
  all_goals split <;> simp_all
  all_goals split <;> rfl

theorem rotate_peer {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none) :
    RelatedPatch (step ⟨.rot .rol .w (.reg .r10) (.imm8 8), 5⟩ s) (step ⟨.rot .rol .w (.reg .r10) (.imm8 8), 5⟩ t) a b := by
  let m := t.mem
  have clean : t = {s with mem := m} := related.1
  have memory : ReadEq m (s.mem.write a b) := related.2
  rw [clean, rotate_mem_change s m running]
  have same : (step ⟨.rot .rol .w (.reg .r10) (.imm8 8), 5⟩ s).mem = s.mem := by
    have h := congrArg Cpu.mem (rotate_mem_change s s.mem running)
    exact h
  exact ⟨rfl, by change ReadEq m ((step ⟨.rot .rol .w (.reg .r10) (.imm8 8), 5⟩ s).mem.write a b); rw [same]; exact memory⟩

theorem bswap_id_mem_change (s : Cpu) (m : Mem) (running : s.ms = none) :
    step ⟨.bswap .d .r11, 3⟩ {s with mem := m} = {step ⟨.bswap .d .r11, 3⟩ s with mem := m} := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Cpu.setRipChecked, Cpu.halt, Ea.offset]
  all_goals split <;> simp_all
  all_goals split <;> rfl

theorem bswap_id_peer {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none) :
    RelatedPatch (step ⟨.bswap .d .r11, 3⟩ s) (step ⟨.bswap .d .r11, 3⟩ t) a b := by
  let m := t.mem
  have clean : t = {s with mem := m} := related.1
  have memory : ReadEq m (s.mem.write a b) := related.2
  rw [clean, bswap_id_mem_change s m running]
  have same : (step ⟨.bswap .d .r11, 3⟩ s).mem = s.mem := by
    have h := congrArg Cpu.mem (bswap_id_mem_change s s.mem running)
    exact h
  exact ⟨rfl, by change ReadEq m ((step ⟨.bswap .d .r11, 3⟩ s).mem.write a b); rw [same]; exact memory⟩

theorem bswap_length_mem_change (s : Cpu) (m : Mem) (running : s.ms = none) :
    step ⟨.bswap .d .rcx, 2⟩ {s with mem := m} = {step ⟨.bswap .d .rcx, 2⟩ s with mem := m} := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Cpu.setRipChecked, Cpu.halt, Ea.offset]
  all_goals split <;> simp_all
  all_goals split <;> rfl

theorem bswap_length_peer {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none) :
    RelatedPatch (step ⟨.bswap .d .rcx, 2⟩ s) (step ⟨.bswap .d .rcx, 2⟩ t) a b := by
  let m := t.mem
  have clean : t = {s with mem := m} := related.1
  have memory : ReadEq m (s.mem.write a b) := related.2
  rw [clean, bswap_length_mem_change s m running]
  have same : (step ⟨.bswap .d .rcx, 2⟩ s).mem = s.mem := by
    have h := congrArg Cpu.mem (bswap_length_mem_change s s.mem running)
    exact h
  exact ⟨rfl, by change ReadEq m ((step ⟨.bswap .d .rcx, 2⟩ s).mem.write a b); rw [same]; exact memory⟩

theorem zero_mem_change (s : Cpu) (m : Mem) (running : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ {s with mem := m} = {step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s with mem := m} := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Cpu.setRipChecked, Cpu.halt, Ea.offset]
  all_goals split <;> simp_all
  all_goals split <;> rfl

theorem zero_peer {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none) :
    RelatedPatch (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s) (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ t) a b := by
  let m := t.mem
  have clean : t = {s with mem := m} := related.1
  have memory : ReadEq m (s.mem.write a b) := related.2
  rw [clean, zero_mem_change s m running]
  have same : (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s).mem = s.mem := by
    have h := congrArg Cpu.mem (zero_mem_change s s.mem running)
    exact h
  exact ⟨rfl, by change ReadEq m ((step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s).mem.write a b); rw [same]; exact memory⟩

theorem return_peer {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none)
    (away : ∀ i, i < 8 → s.regs.rsp + BitVec.ofNat 64 i ≠ a) :
    RelatedPatch (step ⟨.ret, 1⟩ s) (step ⟨.ret, 1⟩ t) a b := by
  let m := t.mem
  have clean : t = {s with mem := m} := related.1
  have memory : ReadEq m (s.mem.write a b) := related.2
  rw [clean]
  have slot : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    apply may_readN
    intro i hi
    rw [memory, Mem.read_write_ne _ _ _ _ (away i hi)]
  rw [Libp2p.VarintLength.X86_64.return_mem_change s m running slot]
  have same : (step ⟨.ret, 1⟩ s).mem = s.mem := by
    simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readMem, Cpu.setReg, Regs.get, Cpu.halt]
    split <;> rfl
  exact ⟨rfl, by change ReadEq m ((step ⟨.ret, 1⟩ s).mem.write a b); rw [same]; exact memory⟩

/-- Every candidate instruction commutes observationally with a peer write
outside its extracted data-access span. -/
theorem step_peer {s t : Cpu} {a : Val} {b : BitVec 8} (k : Nat) (bound : k < 14)
    (related : RelatedPatch s t a b) (running : s.ms = none)
    (noRead : ∀ addr count, (false, addr, count) ∈ candidateDataAccess (instructions[k]?.getD ⟨.ret, 1⟩) s →
      ∀ i, i < count → addr + BitVec.ofNat 64 i ≠ a)
    (noWrite : ∀ addr count, (true, addr, count) ∈ candidateDataAccess (instructions[k]?.getD ⟨.ret, 1⟩) s →
      ∀ i, i < count → a ≠ addr + BitVec.ofNat 64 i) :
    RelatedPatch (step (instructions[k]?.getD ⟨.ret, 1⟩) s)
      (step (instructions[k]?.getD ⟨.ret, 1⟩) t) a b := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
      k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst k
  · have away : ∀ i, i < 8 → s.regs.rdi + BitVec.ofNat 64 i ≠ a := by
      apply noRead s.regs.rdi 8
      simp [candidateDataAccess, operandAccess, instructions, Ea.addr, Ea.offset, Cpu.getReg, Regs.get, Size.bytes]
    simpa [instructions] using load_r9_peer related running away
  · have away : ∀ i, i < 8 → s.regs.rsi + BitVec.ofNat 64 i ≠ a := by
      apply noRead s.regs.rsi 8
      simp [candidateDataAccess, operandAccess, instructions, Ea.addr, Ea.offset, Cpu.getReg, Regs.get, Size.bytes]
    simpa [instructions] using load_r10_peer related running away
  · have away : ∀ i, i < 8 → s.regs.rdx + BitVec.ofNat 64 i ≠ a := by
      apply noRead s.regs.rdx 8
      simp [candidateDataAccess, operandAccess, instructions, Ea.addr, Ea.offset, Cpu.getReg, Regs.get, Size.bytes]
    simpa [instructions] using load_r11_peer related running away
  · have away : ∀ i, i < 8 → s.regs.rcx + BitVec.ofNat 64 i ≠ a := by
      apply noRead s.regs.rcx 8
      simp [candidateDataAccess, operandAccess, instructions, Ea.addr, Ea.offset, Cpu.getReg, Regs.get, Size.bytes]
    simpa [instructions] using load_rcx_peer related running away
  · have away : ∀ i, i < 1 → a ≠ s.regs.r8 + BitVec.ofNat 64 i := by
      apply noWrite s.regs.r8 1
      simp [candidateDataAccess, operandAccess, instructions, Ea.addr, Ea.offset, Cpu.getReg, Regs.get, Size.bytes]
    simpa [instructions] using store_version_peer related running away
  · have away : ∀ i, i < 1 → a ≠ (s.regs.r8 + 1) + BitVec.ofNat 64 i := by
      apply noWrite (s.regs.r8 + 1) 1
      simp [candidateDataAccess, operandAccess, instructions, Ea.addr, Ea.offset, Cpu.getReg, Regs.get, Size.bytes]
    simpa [instructions] using store_type_peer related running away
  · simpa [instructions] using rotate_peer related running
  · have away : ∀ i, i < 2 → a ≠ (s.regs.r8 + 2) + BitVec.ofNat 64 i := by
      apply noWrite (s.regs.r8 + 2) 2
      simp [candidateDataAccess, operandAccess, instructions, Ea.addr, Ea.offset, Cpu.getReg, Regs.get, Size.bytes]
    simpa [instructions] using store_flags_peer related running away
  · simpa [instructions] using bswap_id_peer related running
  · have away : ∀ i, i < 4 → a ≠ (s.regs.r8 + 4) + BitVec.ofNat 64 i := by
      apply noWrite (s.regs.r8 + 4) 4
      simp [candidateDataAccess, operandAccess, instructions, Ea.addr, Ea.offset, Cpu.getReg, Regs.get, Size.bytes]
    simpa [instructions] using store_id_peer related running away
  · simpa [instructions] using bswap_length_peer related running
  · have away : ∀ i, i < 4 → a ≠ (s.regs.r8 + 8) + BitVec.ofNat 64 i := by
      apply noWrite (s.regs.r8 + 8) 4
      simp [candidateDataAccess, operandAccess, instructions, Ea.addr, Ea.offset, Cpu.getReg, Regs.get, Size.bytes]
    simpa [instructions] using store_length_peer related running away
  · simpa [instructions] using zero_peer related running
  · have away : ∀ i, i < 8 → s.regs.rsp + BitVec.ofNat 64 i ≠ a := by
      apply noRead s.regs.rsp 8
      simp [candidateDataAccess, operandAccess, instructions, Ea.addr, Ea.offset, Cpu.getReg, Regs.get, Size.bytes]
    simpa [instructions] using return_peer related running away

theorem loaded_related {base : Val} {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (loaded : ImageLoaded base s.mem)
    (outside : ∀ i, i < image.length → base + BitVec.ofNat 64 i ≠ a) :
    ImageLoaded base t.mem := by
  intro site
  have same : codeBytes t.mem (sitePC base site) instructions[site.val]!.len =
      codeBytes s.mem (sitePC base site) instructions[site.val]!.len := by
    unfold codeBytes
    apply List.map_congr_left
    intro i member
    have inside : i < instructions[site.val]!.len := by simpa using member
    have idx := site_bounds site i inside
    have apart : sitePC base site + BitVec.ofNat 64 i ≠ a := by
      have h := outside (offsets[site.val]! + i) idx
      simpa [sitePC, BitVec.add_assoc, ← BitVec.ofNat_add] using h
    rw [related.2, Mem.read_write_ne _ _ _ _ apart]
  exact same.trans (loaded site)

/-- A decoded live prefix with its operand-derived data observations. -/
inductive IndexedRun (base : Val) (start : Cpu) : List (List (Bool × Val × Nat)) → Cpu → Prop
  | done : IndexedRun base start [] start
  | next {events : List (List (Bool × Val × Nat))} {s : Cpu} (site : Fin 14) :
      IndexedRun base start events s → s.ms = none → ImageLoaded base s.mem →
      s.rip = sitePC base site →
      IndexedRun base start (events ++ [candidateDataAccess (instructionAt site) s])
        (step (instructionAt site) s)

theorem indexed_run_prefix {base : Val} {s : Cpu} (running : s.ms = none) (pc : s.rip = base)
    (loaded : ImageLoaded base s.mem)
    (apart : ∀ i, i < 12 → ∀ j, j < image.length →
      s.regs.r8 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (n : Nat) (bound : n ≤ 14) :
    IndexedRun base s ((List.range n).map (expectedDataAccess s)) (executePrefix s n) := by
  induction n with
  | zero => exact IndexedRun.done
  | succ n ih =>
    have b : n < 14 := by omega
    let site : Fin 14 := ⟨n, b⟩
    have ready := all_ready running pc n b
    have imageLoaded := prefix_image running pc loaded apart n b
    have pcSite : (executePrefix s n).rip = sitePC base site := by
      simpa [sitePC, site, offsets] using ready.2
    have run := IndexedRun.next site (ih (by omega)) ready.1 imageLoaded pcSite
    have hi : n < instructions.length := by simpa [instructions] using b
    have obs := candidate_data_addresses running pc n b
    have eqInst : instructionAt site = instructions[n]?.getD ⟨.ret, 1⟩ := by
      simp [instructionAt, site, getElem!_pos instructions n hi, List.getElem?_eq_getElem hi]
    rw [eqInst, obs] at run
    simpa [List.range_succ, executePrefix] using run

theorem candidate_access_mem (s : Cpu) (m : Mem) (site : Fin 14) :
    candidateDataAccess (instructionAt site) {s with mem := m} =
      candidateDataAccess (instructionAt site) s := by
  obtain ⟨i, bound⟩ := site
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst i <;>
    simp [candidateDataAccess, instructionAt, instructions, operandAccess, Ea.addr, Ea.offset, Cpu.getReg, Regs.get]

/-- One peer write outside code and all observed data spans can move across
an entire live prefix, preserving its observations and bytewise final state. -/
theorem indexed_run_patch {base : Val} {start finish : Cpu} {events : List (List (Bool × Val × Nat))}
    (run : IndexedRun base start events finish) (a : Val) (b : BitVec 8)
    (code : ∀ i, i < image.length → base + BitVec.ofNat 64 i ≠ a)
    (noRead : ∀ e ∈ events, ∀ addr count, (false, addr, count) ∈ e →
      ∀ i, i < count → addr + BitVec.ofNat 64 i ≠ a)
    (noWrite : ∀ e ∈ events, ∀ addr count, (true, addr, count) ∈ e →
      ∀ i, i < count → a ≠ addr + BitVec.ofNat 64 i)
    (patchedStart : Cpu) (initial : RelatedPatch start patchedStart a b) :
    ∃ patchedFinish, IndexedRun base patchedStart events patchedFinish ∧ RelatedPatch finish patchedFinish a b := by
  induction run generalizing patchedStart with
  | done => exact ⟨patchedStart, IndexedRun.done, initial⟩
  | @next events s site prior running loaded pc ih =>
    have priorRead : ∀ e ∈ events, ∀ addr count, (false, addr, count) ∈ e →
        ∀ i, i < count → addr + BitVec.ofNat 64 i ≠ a := by
      intro e mem; exact noRead e (List.mem_append_left _ mem)
    have priorWrite : ∀ e ∈ events, ∀ addr count, (true, addr, count) ∈ e →
        ∀ i, i < count → a ≠ addr + BitVec.ofNat 64 i := by
      intro e mem; exact noWrite e (List.mem_append_left _ mem)
    obtain ⟨middle, replay, related⟩ := ih priorRead priorWrite patchedStart initial
    have member : candidateDataAccess (instructionAt site) s ∈
        events ++ [candidateDataAccess (instructionAt site) s] := by simp
    have r := noRead _ member
    have w := noWrite _ member
    have instr : instructionAt site = instructions[site.val]?.getD ⟨.ret, 1⟩ := by
      have hi : site.val < instructions.length := by simpa [instructions] using site.isLt
      simp [instructionAt, getElem!_pos instructions site.val hi, List.getElem?_eq_getElem hi]
    rw [instr] at r w
    have stepped := step_peer site.val site.isLt related running r w
    rw [← instr] at stepped
    have live : middle.ms = none := (congrArg Cpu.ms related.1).trans running
    have mapped : ImageLoaded base middle.mem := loaded_related related loaded code
    have nextPC : middle.rip = sitePC base site := (congrArg Cpu.rip related.1).trans pc
    have obs : candidateDataAccess (instructionAt site) middle = candidateDataAccess (instructionAt site) s := by
      rw [related.1]
      exact candidate_access_mem s middle.mem site
    refine ⟨step (instructionAt site) middle, ?_, stepped⟩
    simpa only [obs] using IndexedRun.next site replay live mapped nextPC

theorem indexed_run_patches {base : Val} {s t : Cpu} {events : List (List (Bool × Val × Nat))}
    (run : IndexedRun base s events t) (writes : List (Val × BitVec 8))
    (code : ∀ w ∈ writes, ∀ i, i < image.length → base + BitVec.ofNat 64 i ≠ w.1)
    (noRead : ∀ w ∈ writes, ∀ e ∈ events, ∀ addr count, (false, addr, count) ∈ e →
      ∀ i, i < count → addr + BitVec.ofNat 64 i ≠ w.1)
    (noWrite : ∀ w ∈ writes, ∀ e ∈ events, ∀ addr count, (true, addr, count) ∈ e →
      ∀ i, i < count → w.1 ≠ addr + BitVec.ofNat 64 i) :
    ∃ final, IndexedRun base (applyStateWrites s writes) events final ∧
      StateEq (applyStateWrites t writes) final := by
  induction writes generalizing s t with
  | nil => exact ⟨t, run, Libp2p.VarintLength.X86_64.StateEq.refl t⟩
  | cons w rest ih =>
    obtain ⟨middle, replay, relation⟩ := indexed_run_patch run w.1 w.2 (code w (by simp))
      (noRead w (by simp)) (noWrite w (by simp))
      ({s with mem := s.mem.write w.1 w.2} : Cpu) ⟨rfl, fun _ => rfl⟩
    have nextCode : ∀ z ∈ rest, ∀ i, i < image.length → base + BitVec.ofNat 64 i ≠ z.1 := by
      intro z member; exact code z (by simp [member])
    have nextRead : ∀ z ∈ rest, ∀ e ∈ events, ∀ addr count, (false, addr, count) ∈ e →
        ∀ i, i < count → addr + BitVec.ofNat 64 i ≠ z.1 := by
      intro z member; exact noRead z (by simp [member])
    have nextWrite : ∀ z ∈ rest, ∀ e ∈ events, ∀ addr count, (true, addr, count) ∈ e →
        ∀ i, i < count → z.1 ≠ addr + BitVec.ofNat 64 i := by
      intro z member; exact noWrite z (by simp [member])
    obtain ⟨final, later, same⟩ := ih replay nextCode nextRead nextWrite
    change IndexedRun base (applyStateWrites {s with mem := s.mem.write w.1 w.2} rest) events final at later
    have middleEq : StateEq {t with mem := t.mem.write w.1 w.2} middle := relation
    have finalEq := Libp2p.VarintLength.X86_64.StateEq.trans
      (Libp2p.VarintLength.X86_64.StateEq.writes middleEq rest) same
    exact ⟨final, later, finalEq⟩

/-- A disjoint peer byte written before invocation may be commuted through all
14 decoded steps, preserving the EthLib result up to byte observations. -/
theorem invocation_one_peer_refines {base : Val} {s : Cpu} {a : Val} {b : BitVec 8}
    (running : s.ms = none) (pc : s.rip = base) (loaded : ImageLoaded base s.mem)
    (codeApart : ∀ i, i < 12 → ∀ j, j < image.length →
      s.regs.r8 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (stackApart : ∀ i, i < 8 → ∀ j, j < 12 →
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.r8 + BitVec.ofNat 64 j)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (peerCode : ∀ i, i < image.length → base + BitVec.ofNat 64 i ≠ a)
    (peerRead : ∀ e ∈ (List.range 14).map (expectedDataAccess s), ∀ addr count,
      (false, addr, count) ∈ e → ∀ i, i < count → addr + BitVec.ofNat 64 i ≠ a)
    (peerWrite : ∀ e ∈ (List.range 14).map (expectedDataAccess s), ∀ addr count,
      (true, addr, count) ∈ e → ∀ i, i < count → a ≠ addr + BitVec.ofNat 64 i) :
    ∃ t, IndexedRun base {s with mem := s.mem.write a b}
        ((List.range 14).map (expectedDataAccess s)) t ∧
      t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
      ReadEq t.mem ((writeBytes s.mem s.regs.r8
        ((fromWords (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi))
          (UInt64.ofBitVec (s.mem.readSize .q s.regs.rsi))
          (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdx))
          (UInt64.ofBitVec (s.mem.readSize .q s.regs.rcx))).map UInt8.toBitVec)).write a b) := by
  have run := indexed_run_prefix running pc loaded codeApart 14 (by omega)
  rw [executePrefix_complete] at run
  obtain ⟨t, replay, related⟩ := indexed_run_patch run a b peerCode peerRead peerWrite
    ({s with mem := s.mem.write a b} : Cpu) ⟨rfl, fun _ => rfl⟩
  have result := invocation_refines_disjoint s running stackApart target
  refine ⟨t, replay, ?_⟩
  have state := related.1
  have mem := related.2
  rw [result.2.2.2.2] at mem
  exact ⟨(congrArg (fun x => x.regs.rax) state).trans result.1,
    (congrArg (fun x => x.regs.rsp) state).trans result.2.1,
    (congrArg Cpu.rip state).trans result.2.2.1,
    (congrArg Cpu.ms state).trans result.2.2.2.1, mem⟩

theorem IndexedRun.empty {base : Val} {s t : Cpu} {events : List (List (Bool × Val × Nat))}
    (run : IndexedRun base s events t) (empty : events = []) : t = s := by
  induction run with
  | done => rfl
  | next site prior running loaded pc ih => simp at empty

theorem IndexedRun.uncons {base : Val} {s t : Cpu} {events : List (List (Bool × Val × Nat))}
    (run : IndexedRun base s events t) : ∀ e rest, events = e :: rest →
    ∃ site : Fin 14, s.ms = none ∧ ImageLoaded base s.mem ∧ s.rip = sitePC base site ∧
      candidateDataAccess (instructionAt site) s = e ∧
      IndexedRun base (step (instructionAt site) s) rest t := by
  induction run with
  | done => intro e rest eq; contradiction
  | @next events state site prior running loaded pc ih =>
    intro e rest eq
    cases events with
    | nil =>
      have sameState := prior.empty rfl
      subst state
      simp only [List.nil_append, List.cons.injEq, List.nil_eq] at eq
      obtain ⟨same, tail⟩ := eq
      subst e
      subst rest
      exact ⟨site, running, loaded, pc, rfl, IndexedRun.done⟩
    | cons first tail =>
      simp only [List.cons_append, List.cons.injEq] at eq
      obtain ⟨same, remainder⟩ := eq
      subst e
      subst rest
      obtain ⟨firstSite, firstRunning, firstLoaded, firstPC, observed, later⟩ := ih first tail rfl
      exact ⟨firstSite, firstRunning, firstLoaded, firstPC, observed,
        IndexedRun.next site later running loaded pc⟩

/-- Concrete CPU steps and peer byte writes interleaved at instruction boundaries. -/
inductive Interleaves (base : Val) : Cpu → List (List (Bool × Val × Nat)) → Cpu → Prop
  | done (s : Cpu) : Interleaves base s [] s
  | cpu {s final : Cpu} {events : List (List (Bool × Val × Nat))} (site : Fin 14) :
      s.ms = none → ImageLoaded base s.mem → s.rip = sitePC base site →
      liveFetch base s = some (instructionAt site) →
      Interleaves base (step (instructionAt site) s) events final →
      Interleaves base s (candidateDataAccess (instructionAt site) s :: events) final
  | peer {s final : Cpu} {events : List (List (Bool × Val × Nat))} (a : Val) (b : BitVec 8) :
      Interleaves base {s with mem := s.mem.write a b} events final → Interleaves base s events final

theorem peers_before {base : Val} {s t : Cpu} {events : List (List (Bool × Val × Nat))}
    (writes : List (Val × BitVec 8))
    (run : Interleaves base (applyStateWrites s writes) events t) : Interleaves base s events t := by
  induction writes generalizing s with
  | nil => exact run
  | cons w tail ih => exact Interleaves.peer w.1 w.2 (ih run)

/-- Any finite peer-write schedule disjoint from code and observed data spans
is realized at instruction boundaries with bytewise equivalent final state. -/
theorem indexed_run_schedule {base : Val} {s t : Cpu} {events : List (List (Bool × Val × Nat))}
    (run : IndexedRun base s events t) (slots : List (List (Val × BitVec 8)))
    (size : slots.length = events.length + 1)
    (code : ∀ w ∈ slots.flatten, ∀ i, i < image.length → base + BitVec.ofNat 64 i ≠ w.1)
    (noRead : ∀ w ∈ slots.flatten, ∀ e ∈ events, ∀ addr count, (false, addr, count) ∈ e →
      ∀ i, i < count → addr + BitVec.ofNat 64 i ≠ w.1)
    (noWrite : ∀ w ∈ slots.flatten, ∀ e ∈ events, ∀ addr count, (true, addr, count) ∈ e →
      ∀ i, i < count → w.1 ≠ addr + BitVec.ofNat 64 i) :
    ∃ final, Interleaves base s events final ∧ StateEq (applyStateWrites t slots.flatten) final := by
  induction events generalizing s t slots with
  | nil =>
    have eq := run.empty rfl
    subst t
    cases slots with
    | nil => simp at size
    | cons first tail =>
      have tailNil : tail = [] := by
        cases tail with
        | nil => rfl
        | cons x xs => simp at size
      subst tail
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      exact ⟨applyStateWrites s first, peers_before first (.done _),
        Libp2p.VarintLength.X86_64.StateEq.refl _⟩
  | cons event rest ih =>
    cases slots with
    | nil => simp at size
    | cons first later =>
      have laterSize : later.length = rest.length + 1 := by simpa using size
      have firstCode : ∀ w ∈ first, ∀ i, i < image.length → base + BitVec.ofNat 64 i ≠ w.1 := by
        intro w member; apply code w; simp [member]
      have firstRead : ∀ w ∈ first, ∀ e ∈ event :: rest, ∀ addr count, (false, addr, count) ∈ e →
          ∀ i, i < count → addr + BitVec.ofNat 64 i ≠ w.1 := by
        intro w member; apply noRead w; simp [member]
      have firstWrite : ∀ w ∈ first, ∀ e ∈ event :: rest, ∀ addr count, (true, addr, count) ∈ e →
          ∀ i, i < count → w.1 ≠ addr + BitVec.ofNat 64 i := by
        intro w member; apply noWrite w; simp [member]
      have laterCode : ∀ w ∈ later.flatten, ∀ i, i < image.length → base + BitVec.ofNat 64 i ≠ w.1 := by
        intro w member; apply code w; simp [member]
      have laterRead : ∀ w ∈ later.flatten, ∀ e ∈ rest, ∀ addr count, (false, addr, count) ∈ e →
          ∀ i, i < count → addr + BitVec.ofNat 64 i ≠ w.1 := by
        intro w member e emem; apply noRead w <;> simp [member, emem]
      have laterWrite : ∀ w ∈ later.flatten, ∀ e ∈ rest, ∀ addr count, (true, addr, count) ∈ e →
          ∀ i, i < count → w.1 ≠ addr + BitVec.ofNat 64 i := by
        intro w member e emem; apply noWrite w <;> simp [member, emem]
      obtain ⟨middle, replay, middleEq⟩ := indexed_run_patches run first firstCode firstRead firstWrite
      obtain ⟨site, live, loaded, pc, observed, restSteps⟩ := replay.uncons event rest rfl
      obtain ⟨scheduled, scheduledRun, scheduledEq⟩ := ih restSteps later laterSize laterCode laterRead laterWrite
      have fetched := liveFetch_site site loaded pc
      have all := Interleaves.cpu site live loaded pc fetched scheduledRun
      rw [observed] at all
      have combined := peers_before first all
      have finalEq := Libp2p.VarintLength.X86_64.StateEq.trans
        (Libp2p.VarintLength.X86_64.StateEq.writes middleEq later.flatten) scheduledEq
      refine ⟨scheduled, combined, ?_⟩
      simpa [List.flatten_cons, Libp2p.VarintLength.X86_64.applyStateWrites_append] using finalEq

theorem apply_writes_state (s : Cpu) (writes : List (Val × BitVec 8)) :
    applyStateWrites s writes = {s with mem := (applyStateWrites s writes).mem} := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change applyStateWrites {s with mem := s.mem.write w.1 w.2} rest = _
    rw [ih]
    rfl

def referenceMemory (s : Cpu) : Mem :=
  writeBytes s.mem s.regs.r8
    ((fromWords (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi))
      (UInt64.ofBitVec (s.mem.readSize .q s.regs.rsi))
      (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdx))
      (UInt64.ofBitVec (s.mem.readSize .q s.regs.rcx))).map UInt8.toBitVec)

def referenceState (s : Cpu) : Cpu := {(executeCall s) with mem := referenceMemory s}

/-- Actual instruction-boundary peer interleavings refine the EthLib result,
up to byte observations of the peer writes outside the call footprint. -/
theorem invocation_concurrent_refines {base : Val} {s : Cpu}
    (running : s.ms = none) (pc : s.rip = base) (loaded : ImageLoaded base s.mem)
    (codeApart : ∀ i, i < 12 → ∀ j, j < image.length →
      s.regs.r8 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (stackApart : ∀ i, i < 8 → ∀ j, j < 12 →
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.r8 + BitVec.ofNat 64 j)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (slots : List (List (Val × BitVec 8))) (size : slots.length = 15)
    (code : ∀ w ∈ slots.flatten, ∀ i, i < image.length → base + BitVec.ofNat 64 i ≠ w.1)
    (noRead : ∀ w ∈ slots.flatten, ∀ e ∈ (List.range 14).map (expectedDataAccess s), ∀ addr count,
      (false, addr, count) ∈ e → ∀ i, i < count → addr + BitVec.ofNat 64 i ≠ w.1)
    (noWrite : ∀ w ∈ slots.flatten, ∀ e ∈ (List.range 14).map (expectedDataAccess s), ∀ addr count,
      (true, addr, count) ∈ e → ∀ i, i < count → w.1 ≠ addr + BitVec.ofNat 64 i) :
    ∃ t, Interleaves base s ((List.range 14).map (expectedDataAccess s)) t ∧
      t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
      t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
      t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧
      ReadEq t.mem (applyStateWrites (referenceState s) slots.flatten).mem := by
  have run := indexed_run_prefix running pc loaded codeApart 14 (by omega)
  rw [executePrefix_complete] at run
  have count : slots.length = ((List.range 14).map (expectedDataAccess s)).length + 1 := by simpa using size
  obtain ⟨t, interleaved, related⟩ := indexed_run_schedule run slots count code noRead noWrite
  have result := invocation_refines_disjoint s running stackApart target
  have initialState := apply_writes_state (executeCall s) slots.flatten
  have state := related.1.trans (congrArg (fun x : Cpu => {x with mem := t.mem}) initialState)
  have memory := related.2
  have same : referenceState s = executeCall s := by
    unfold referenceState referenceMemory
    rw [← result.2.2.2.2]
  rw [same]
  have valid : canonical ((outputMemory s).readSize .q s.regs.rsp) = true := by
    rw [outputMemory_return_address s running stackApart]
    exact target
  have regs := executeCall_callee_saved s running valid
  exact ⟨t, interleaved, (congrArg (fun x => x.regs.rax) state).trans result.1,
    (congrArg (fun x => x.regs.rsp) state).trans result.2.1,
    (congrArg Cpu.rip state).trans result.2.2.1,
    (congrArg Cpu.ms state).trans result.2.2.2.1,
    (congrArg (fun x => x.regs.rbx) state).trans regs.1,
    (congrArg (fun x => x.regs.rbp) state).trans regs.2.1,
    (congrArg (fun x => x.regs.r12) state).trans regs.2.2.1,
    (congrArg (fun x => x.regs.r13) state).trans regs.2.2.2.1,
    (congrArg (fun x => x.regs.r14) state).trans regs.2.2.2.2.1,
    (congrArg (fun x => x.regs.r15) state).trans regs.2.2.2.2.2.1,
    (congrArg (fun x => x.regs.rdi) state).trans regs.2.2.2.2.2.2.1,
    (congrArg (fun x => x.regs.rsi) state).trans regs.2.2.2.2.2.2.2, memory⟩

end Libp2p.YamuxHeader.X86_64
