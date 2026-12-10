import Models.VarintLengthX86_64
import Proofs.VarintLength

namespace Libp2p.VarintLength.X86_64
open X86

def iterationTrace (base : Val) : List Observation :=
  [⟨base + 8, 7, none, none⟩, ⟨base + 15, 2, none, none⟩,
   ⟨base + 17, 4, none, none⟩, ⟨base + 21, 3, none, none⟩,
   ⟨base + 24, 2, none, none⟩]


def finishTrace (base output stack : Val) : List Observation :=
  [⟨base + 8, 7, none, none⟩, ⟨base + 15, 2, none, none⟩,
   ⟨base + 26, 3, none, some (output, 8)⟩, ⟨base + 29, 2, none, none⟩,
   ⟨base + 31, 1, some (stack, 8), none⟩]


def callTrace (base : Val) (s : Cpu) : List Observation :=
  [⟨base, 3, some (s.regs.rdi, 8), none⟩, ⟨base + 3, 5, none, none⟩] ++
  (List.replicate (reference (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi)) - 1)
    (iterationTrace base)).flatten ++ finishTrace base s.regs.rsi s.regs.rsp


def ReadEq (m n : Mem) : Prop := ∀ a, m.read a = n.read a


inductive Interleaves (base : Val) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : Interleaves base s [] s
  | cpu {s final : Cpu} {i : Instr} {trace : List Observation} :
      s.ms = none → fetch base s = some i → Interleaves base (step i s) trace final →
      Interleaves base s (observe s i :: trace) final
  | peer {s final : Cpu} {trace : List Observation} (a : Val) (b : BitVec 8) :
      Interleaves base {s with mem := s.mem.write a b} trace final → Interleaves base s trace final


def applyStateWrites (s : Cpu) (writes : List (Val × BitVec 8)) : Cpu :=
  writes.foldl (fun state w => {state with mem := state.mem.write w.1 w.2}) s

def StateEq (s t : Cpu) : Prop := t = {s with mem := t.mem} ∧ ReadEq t.mem s.mem


def ambient (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx)


def ReturnDisjoint (s : Cpu) : Prop :=
  ∀ i < 8, ∀ j < 8, s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j


def Preserved (a b : Regs) : Prop :=
  a.rbx = b.rbx ∧ a.rbp = b.rbp ∧ a.r12 = b.r12 ∧ a.r13 = b.r13 ∧
  a.r14 = b.r14 ∧ a.r15 = b.r15 ∧ a.rdi = b.rdi ∧ a.rsi = b.rsi


end Libp2p.VarintLength.X86_64
