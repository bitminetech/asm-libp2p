import Models.ShellBindX86_64MacOS
import Models.PeerReleaseX86_64Contract

namespace Libp2p.ShellBind.X86_64.MacOS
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
  ∀ i : Fin 103, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + word offsets[i.val]! + word j.val) 1

def readSite (s : Cpu) (i : Nat) : Option (Word × Nat) :=
  match i with
    | 18 => some (s.regs.rbx+96,8)
    | 21 => some (s.regs.rbp,8)
    | 32 => some (s.regs.rsp+48,8)
    | 65 => some (s.regs.rsp+176,8)
    | 80 => some (s.regs.rbx+96,8)
    | 90 => some (s.regs.rax,4)
    | 96 => some (s.regs.rsp,8)
    | 97 => some (s.regs.rsp,8)
    | 98 => some (s.regs.rsp,8)
    | 99 => some (s.regs.rsp,8)
    | 100 => some (s.regs.rsp,8)
    | 101 => some (s.regs.rsp,8)
    | 102 => some (s.regs.rsp,8)
    | _ => none

def writeSite (s : Cpu) (i : Nat) : Option (Word × Nat) :=
  match i with
    | 0 => some (s.regs.rsp-8,8)
    | 1 => some (s.regs.rsp-8,8)
    | 2 => some (s.regs.rsp-8,8)
    | 3 => some (s.regs.rsp-8,8)
    | 4 => some (s.regs.rsp-8,8)
    | 5 => some (s.regs.rsp-8,8)
    | 11 => some (s.regs.r12,8)
    | 12 => some (s.regs.r12+8,8)
    | 13 => some (s.regs.r12+16,8)
    | 14 => some (s.regs.r12+24,8)
    | 15 => some (s.regs.r12+32,8)
    | 16 => some (s.regs.r12+40,8)
    | 25 => some (s.regs.rsp+48,8)
    | 26 => some (s.regs.rsp+56,8)
    | 27 => some (s.regs.rsp+64,8)
    | 28 => some (s.regs.rsp+72,8)
    | 29 => some (s.regs.rsp+80,8)
    | 31 => some (s.regs.rsp-8,8)
    | 38 => some (s.regs.rsp+200,8)
    | 44 => some (s.regs.rsp-8,8)
    | 45 => some (s.regs.rsp+200,8)
    | 51 => some (s.regs.rsp-8,8)
    | 52 => some (s.regs.rsp+200,8)
    | 58 => some (s.regs.rsp-8,8)
    | 62 => some (s.regs.rsp-8,8)
    | 66 => some (s.regs.rsp-8,8)
    | 69 => some (s.regs.rsp+176,8)
    | 73 => some (s.regs.rsp-8,8)
    | 79 => some (s.regs.rsp-8,8)
    | 81 => some (s.regs.r12+8,8)
    | 82 => some (s.regs.rbx+s.regs.rax*8+104,8)
    | 84 => some (s.regs.rbx+96,8)
    | 89 => some (s.regs.rsp-8,8)
    | 92 => some (s.regs.rsp-8,8)
    | 93 => some (s.regs.r12,8)
    | _ => none

def observationAt (s : Cpu) (i : Nat) : Observation :=
  ⟨s.rip,instructions[i]!.len,readSite s i,writeSite s i⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)


inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 103)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t

def Preserved (s t : Cpu) : Prop := Kept s t ∧ t.rip = ret s ∧
  t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none

end Libp2p.ShellBind.X86_64.MacOS
