import Proofs.OutDropX86_64Reserve

namespace Libp2p.OutDrop.X86_64

open X86
open MplexHeader (Span Disjoint)
open MplexHeader.X86_64.Memory (Agree)
open VarintPut.X86_64 (Observation)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

theorem stackOffset (s : Cpu) (k : Nat) :
    slot s 1 + BitVec.ofNat 64 (8*k) = slot s (1+k) := by
  simp only [slot, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

theorem prepare8 {base : Val} {s : Cpu} (e : Entry base s) :
    Step base (prepared base s 8) (prepared base s 9) (wrapperEvent base s 8) := by
  have addr : slot s 1 + 56#64 = slot s 8 := stackOffset s 7
  refine wrapperStep 8 (preparedImage e 8) e.running rfl
    ((instructionEffect8 (prepared base s 8) e.running).trans ?_) ?_
  · simp [effect, prepared, store, writeSlot, savedWord, savedWords, Cpu.setRip,
      Cpu.setReg, Value.writeView, Regs.set, site, offsets, BitVec.add_assoc, addr]
    <;> rfl
  · change observe (prepared base s 8) instructions[8]! = _
    simp [observe, VarintPut.X86_64.observe, instructions, sites, wrapperEvent, prepared,
      Ea.addr, Ea.offset, Regs.get, addr]

theorem prepare9 {base : Val} {s : Cpu} (e : Entry base s) :
    Step base (prepared base s 9) (prepared base s 10) (wrapperEvent base s 9) := by
  have addr : slot s 1 + 64#64 = slot s 9 := stackOffset s 8
  refine wrapperStep 9 (preparedImage e 9) e.running rfl
    ((instructionEffect9 (prepared base s 9) e.running).trans ?_) ?_
  · simp [effect, prepared, store, writeSlot, savedWord, savedWords, Cpu.setRip,
      Cpu.setReg, Value.writeView, Regs.set, site, offsets, BitVec.add_assoc, addr]
    <;> rfl
  · change observe (prepared base s 9) instructions[9]! = _
    simp [observe, VarintPut.X86_64.observe, instructions, sites, wrapperEvent, prepared,
      Ea.addr, Ea.offset, Regs.get, addr]

theorem prepare10 {base : Val} {s : Cpu} (e : Entry base s) :
    Step base (prepared base s 10) (prepared base s 11) (wrapperEvent base s 10) := by
  refine wrapperStep 10 (preparedImage e 10) e.running rfl
    ((instructionEffect10 (prepared base s 10) e.running).trans ?_) ?_
  · simp [effect, prepared, store, writeSlot, savedWord, savedWords, Cpu.setRip,
      Cpu.setReg, Value.writeView, Regs.set, site, offsets, BitVec.add_assoc]
    <;> rfl
  · change observe (prepared base s 10) instructions[10]! = _
    simp [observe, VarintPut.X86_64.observe, instructions, sites, wrapperEvent, prepared,
      Ea.addr, Ea.offset, Regs.get]

theorem prepare11 {base : Val} {s : Cpu} (e : Entry base s) :
    Step base (prepared base s 11) (prepared base s 12) (wrapperEvent base s 11) := by
  have addr : slot s 1 + 8#64 = slot s 2 := stackOffset s 1
  refine wrapperStep 11 (preparedImage e 11) e.running rfl
    ((instructionEffect11 (prepared base s 11) e.running).trans ?_) ?_
  · simp [effect, prepared, store, writeSlot, savedWord, savedWords, Cpu.setRip,
      Cpu.setReg, Value.writeView, Regs.set, site, offsets, BitVec.add_assoc, addr]
    <;> rfl
  · change observe (prepared base s 11) instructions[11]! = _
    simp [observe, VarintPut.X86_64.observe, instructions, sites, wrapperEvent, prepared,
      Ea.addr, Ea.offset, Regs.get, addr]

theorem prepare12 {base : Val} {s : Cpu} (e : Entry base s) :
    Step base (prepared base s 12) (prepared base s 13) (wrapperEvent base s 12) := by
  have addr : slot s 1 + 16#64 = slot s 3 := stackOffset s 2
  refine wrapperStep 12 (preparedImage e 12) e.running rfl
    ((instructionEffect12 (prepared base s 12) e.running).trans ?_) ?_
  · simp [effect, prepared, store, writeSlot, savedWord, savedWords, Cpu.setRip,
      Cpu.setReg, Value.writeView, Regs.set, site, offsets, BitVec.add_assoc, addr]
    <;> rfl
  · change observe (prepared base s 12) instructions[12]! = _
    simp [observe, VarintPut.X86_64.observe, instructions, sites, wrapperEvent, prepared,
      Ea.addr, Ea.offset, Regs.get, addr]

theorem prepare13 {base : Val} {s : Cpu} (e : Entry base s) :
    Step base (prepared base s 13) (prepared base s 14) (wrapperEvent base s 13) := by
  have addr : slot s 1 + 24#64 = slot s 4 := stackOffset s 3
  refine wrapperStep 13 (preparedImage e 13) e.running rfl
    ((instructionEffect13 (prepared base s 13) e.running).trans ?_) ?_
  · simp [effect, prepared, store, writeSlot, savedWord, savedWords, Cpu.setRip,
      Cpu.setReg, Value.writeView, Regs.set, site, offsets, BitVec.add_assoc, addr]
    <;> rfl
  · change observe (prepared base s 13) instructions[13]! = _
    simp [observe, VarintPut.X86_64.observe, instructions, sites, wrapperEvent, prepared,
      Ea.addr, Ea.offset, Regs.get, addr]

theorem prepare14 {base : Val} {s : Cpu} (e : Entry base s) :
    Step base (prepared base s 14) (prepared base s 15) (wrapperEvent base s 14) := by
  have addr : slot s 1 + 32#64 = slot s 5 := stackOffset s 4
  refine wrapperStep 14 (preparedImage e 14) e.running rfl
    ((instructionEffect14 (prepared base s 14) e.running).trans ?_) ?_
  · simp [effect, prepared, store, writeSlot, savedWord, savedWords, Cpu.setRip,
      Cpu.setReg, Value.writeView, Regs.set, site, offsets, BitVec.add_assoc, addr]
    <;> rfl
  · change observe (prepared base s 14) instructions[14]! = _
    simp [observe, VarintPut.X86_64.observe, instructions, sites, wrapperEvent, prepared,
      Ea.addr, Ea.offset, Regs.get, addr]

theorem prepare15 {base : Val} {s : Cpu} (e : Entry base s) :
    Step base (prepared base s 15) (prepared base s 16) (wrapperEvent base s 15) := by
  have addr : slot s 1 + 40#64 = slot s 6 := stackOffset s 5
  refine wrapperStep 15 (preparedImage e 15) e.running rfl
    ((instructionEffect15 (prepared base s 15) e.running).trans ?_) ?_
  · simp [effect, prepared, store, writeSlot, savedWord, savedWords, Cpu.setRip,
      Cpu.setReg, Value.writeView, Regs.set, site, offsets, BitVec.add_assoc, addr]
    <;> rfl
  · change observe (prepared base s 15) instructions[15]! = _
    simp [observe, VarintPut.X86_64.observe, instructions, sites, wrapperEvent, prepared,
      Ea.addr, Ea.offset, Regs.get, addr]

theorem prepare16 {base : Val} {s : Cpu} (e : Entry base s) :
    Step base (prepared base s 16) (prepared base s 17) (wrapperEvent base s 16) := by
  refine wrapperStep 16 (preparedImage e 16) e.running rfl
    ((instructionEffect16 (prepared base s 16) e.running).trans ?_) ?_
  · simp [effect, prepared, store, writeSlot, savedWord, savedWords, Cpu.setRip,
      Cpu.setReg, Value.writeView, Regs.set, site, offsets, BitVec.add_assoc]
    <;> rfl
  · rfl

theorem prepare17 {base : Val} {s : Cpu} (e : Entry base s) :
    Step base (prepared base s 17) (prepared base s 18) (wrapperEvent base s 17) := by
  have addr : slot s 1 + 48#64 = slot s 7 := stackOffset s 6
  refine wrapperStep 17 (preparedImage e 17) e.running rfl
    ((instructionEffect17 (prepared base s 17) e.running).trans ?_) ?_
  · simp [effect, prepared, store, writeSlot, savedWord, savedWords, Cpu.setRip,
      Cpu.setReg, Value.writeView, Regs.set, site, offsets, BitVec.add_assoc, addr]
    <;> rfl
  · rfl

theorem prepare18 {base : Val} {s : Cpu} (e : Entry base s) :
    Step base (prepared base s 18) (prepared base s 19) (wrapperEvent base s 18) := by
  refine wrapperStep 18 (preparedImage e 18) e.running rfl
    ((instructionEffect18 (prepared base s 18) e.running).trans ?_) ?_
  · simp [effect, prepared, store, writeSlot, savedWord, savedWords, Cpu.setRip,
      Cpu.setReg, Value.writeView, Regs.set, site, offsets, BitVec.add_assoc]
    <;> rfl
  · rfl


end Libp2p.OutDrop.X86_64
