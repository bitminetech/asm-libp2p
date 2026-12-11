import Models.ConnHandleX86_64
import Requirements.HandleX86_64
import Reference.ConnHandle
import Proofs.MplexHeader

namespace Libp2p.ConnHandle.X86_64

open X86
open MplexHeader (Disjoint Span)

variable [placement : Placement]

def frame (s : Cpu) : Val := s.regs.rsp - 56#64

def privateStack (s : Cpu) : Val := s.regs.rsp - 64#64

def descriptor (s : Cpu) : Val := frame s + 32#64

structure Entry (base : Val) (s : Cpu) (extent : Nat) (pick : Selection extent) : Prop where
  wrapper : HasImage base s.mem
  callee : Handle.X86_64.ImageLoaded (leaf base) s.mem
  running : s.ms = none
  entryPC : s.rip = base
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stateAligned : s.regs.rdi.toNat % 8 = 0
  inputAligned : s.regs.rsi.toNat % 8 = 0
  outputAligned : s.regs.rdx.toNat % 8 = 0
  stateExtent : s.regs.rdi.toNat + extent ≤ 2^64
  inputExtent : s.regs.rsi.toNat + 8 ≤ 2^64
  outputExtent : s.regs.rdx.toNat + 8 ≤ 2^64
  frameExtent : 64 ≤ s.regs.rsp.toNat ∧ s.regs.rsp.toNat + 8 ≤ 2^64
  stateReadable : ∀ i : Fin extent, canonical (s.regs.rdi + BitVec.ofNat 64 i.val) = true
  inputReadable : ∀ i : Fin 8, canonical (s.regs.rsi + BitVec.ofNat 64 i.val) = true
  outputWritable : ∀ i : Fin 8, canonical (s.regs.rdx + BitVec.ofNat 64 i.val) = true
  frameAccessible : ∀ i : Fin 72, canonical (privateStack s + BitVec.ofNat 64 i.val) = true
  calleePC : canonical (leaf base) = true
  resumePC : canonical (base + 49#64) = true
  returnPC : canonical (s.mem.readSize .q s.regs.rsp) = true
  offsetWord : s.mem.readSize .q s.regs.rsi = inputOffset pick
  tableWord : s.mem.readSize .q (s.regs.rdi + 1296#64) = BitVec.ofNat 64 pick.table.start
  stateFrame : Disjoint s.regs.rdi extent (privateStack s) 72
  inputFrame : Disjoint s.regs.rsi 8 (privateStack s) 72
  outputFrame : Disjoint s.regs.rdx 8 (privateStack s) 72
  inputState : Disjoint s.regs.rsi 8 s.regs.rdi extent
  outputState : Disjoint s.regs.rdx 8 s.regs.rdi extent
  outputInput : Disjoint s.regs.rdx 8 s.regs.rsi 8
  wrapperFrame : Disjoint base image.length (privateStack s) 72
  calleeFrame : Disjoint (leaf base) Handle.X86_64.image.length (privateStack s) 72
  outputWrapper : Disjoint s.regs.rdx 8 base image.length
  outputCallee : Disjoint s.regs.rdx 8 (leaf base) Handle.X86_64.image.length
  codeSeparate : Disjoint base image.length (leaf base) Handle.X86_64.image.length
  returnOutside : ¬ Span base image.length (s.mem.readSize .q s.regs.rsp) ∧
    ¬ Span (leaf base) Handle.X86_64.image.length (s.mem.readSize .q s.regs.rsp)

inductive WrapperStep (base : Val) : Cpu → Cpu → Handle.X86_64.Event → Prop
  | exec {s : Cpu} (i : Fin 11)
      (running : s.ms = none)
      (fetched : fetch base s = some instructions[i.val]!) :
      WrapperStep base s (X86.step instructions[i.val]! s)
        (Handle.X86_64.observation s instructions[i.val]!)

inductive Step (base : Val) : Cpu → Cpu → Handle.X86_64.Event → Prop
  | caller : WrapperStep base s t event → Step base s t event
  | callee : Handle.X86_64.ObservedStep (leaf base) s t event → Step base s t event

inductive Retires (base : Val) : List Handle.X86_64.Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Retires base [] s s
  | next : Step base s t event → Retires base trace t u → Retires base (event :: trace) s u

end Libp2p.ConnHandle.X86_64
