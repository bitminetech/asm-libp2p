import Proofs.YamuxHeaderX86_64Live
import Proofs.VarintLengthX86_64Concurrency

set_option linter.unusedSimpArgs false

namespace Libp2p.YamuxHeader.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ReadEq RelatedPatch readEq_patch write_commute writeN_commute may_readN)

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

end Libp2p.YamuxHeader.X86_64
