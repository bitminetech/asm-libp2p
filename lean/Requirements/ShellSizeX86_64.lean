import Models.ShellSizeX86_64
import Models.VarintLengthX86_64Trace
import Reference.ShellSize

namespace Libp2p.ShellSize.X86_64
open X86

structure Entry (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  codeExtent : base.toNat + image.length ≤ 2 ^ 64
  failureTarget : canonical (base + 85#64) = true
  inputAligned : s.regs.rdi.toNat % 8 = 0
  outputAligned : s.regs.rsi.toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  inputExtent : s.regs.rdi.toNat + 16 ≤ 2 ^ 64
  outputExtent : s.regs.rsi.toNat + 8 ≤ 2 ^ 64
  stackExtent : s.regs.rsp.toNat + 8 < 2 ^ 64
  inputSeparate : ∀ i < 16, ∀ j < 8,
    s.regs.rdi + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j
  codeSeparate : ∀ i < image.length, ∀ j < 8,
    base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j
  returnSeparate : VarintLength.X86_64.ReturnDisjoint s
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ off ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off

def params (s : Cpu) : Params :=
  ⟨s.mem.readSize .q (s.regs.get .rdi), s.mem.readSize .q (s.regs.get .rdi + 8#64)⟩

def referenceMemory (s : Cpu) : Mem :=
  match reference (params s) with
  | .ok size => s.mem.writeSize .q s.regs.rsi (BitVec.ofNat 64 size)
  | .invalidConfig => s.mem

def path (p : Params) : List Nat :=
  if p.capacity = 0#64 then [0, 1, 2, 3, 23, 24]
  else if 65536 < p.capacity.toNat then [0, 1, 2, 3, 4, 5, 23, 24]
  else if p.buffer.toNat < 4096 then [0, 1, 2, 3, 4, 5, 6, 7, 23, 24]
  else if 1073741824 < p.buffer.toNat then List.range 10 ++ [23, 24]
  else List.range 23

end Libp2p.ShellSize.X86_64
