import Models.ShellFlushX86_64MacOS
import Models.PeerReleaseX86_64Contract

namespace Libp2p.ShellFlush.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def Kept (s t : Cpu) : Prop :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
  t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
  t.mxcsr &&& 0xffffffc0#32 = s.mxcsr &&& 0xffffffc0#32

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 84, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + word offsets[i.val]! + word j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 9 => some (s.regs.rbx+24,8)
    | 12 => some (s.regs.rsi,8)
    | 13 => some (s.regs.rsi+8,8)
    | 14 => some (s.regs.rsi+16,8)
    | 20 => some (s.regs.rbx,8)
    | 29 => some (s.regs.rax,4)
    | 55 => some (s.regs.rbx+8,8)
    | 77 => some (s.regs.rsp,8)
    | 78 => some (s.regs.rsp,8)
    | 79 => some (s.regs.rsp,8)
    | 80 => some (s.regs.rsp,8)
    | 81 => some (s.regs.rsp,8)
    | 82 => some (s.regs.rsp,8)
    | 83 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 0 => some (s.regs.rsp-8,8)
    | 1 => some (s.regs.rsp-8,8)
    | 2 => some (s.regs.rsp-8,8)
    | 3 => some (s.regs.rsp-8,8)
    | 4 => some (s.regs.rsp-8,8)
    | 5 => some (s.regs.rsp-8,8)
    | 25 => some (s.regs.rsp-8,8)
    | 28 => some (s.regs.rsp-8,8)
    | 42 => some (s.regs.rdi,8)
    | 43 => some (s.regs.rdi+8,8)
    | 44 => some (s.regs.rdi+16,8)
    | 45 => some (s.regs.rdi+24,8)
    | 46 => some (s.regs.rdi+32,8)
    | 48 => some (s.regs.rdi+40,8)
    | 51 => some (s.regs.rsp-8,8)
    | 52 => some (s.regs.rbx+24,8)
    | 57 => some (s.regs.rsp+48,8)
    | 58 => some (s.regs.rsp+56,8)
    | 59 => some (s.regs.rsp+64,8)
    | 61 => some (s.regs.rsp-8,8)
    | 72 => some (s.regs.rsp+48,8)
    | 74 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)


inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 84)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t

def Preserved (s t : Cpu) : Prop := Kept s t ∧ t.rip = ret s ∧
  t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none

end Libp2p.ShellFlush.X86_64.MacOS
