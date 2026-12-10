import Proofs.YamuxHeaderX86_64Live
import Proofs.VarintLengthX86_64Concurrency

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

end Libp2p.YamuxHeader.X86_64
