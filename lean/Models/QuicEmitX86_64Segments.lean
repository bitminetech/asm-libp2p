import Models.QuicEmitX86_64Placement
import Requirements.QuicEmit
import Requirements.PeerReleaseX86_64Equal

set_option maxRecDepth 10000
namespace Libp2p.QuicEmit.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
abbrev ptr (s : Cpu) := s.regs.rdi
def frame (s : Cpu) := s.regs.rsp-120
def link (s : Cpu) := frame s-8
abbrev arg (s : Cpu) := s.regs.rsi
abbrev dst (s : Cpu) := s.regs.rdx
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 176, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 9 => some (s.regs.rsi,8)
    | 10 => some (s.regs.rsi+0x8,8)
    | 12 => some (s.regs.rbp+0x18,8)
    | 14 => some (s.regs.rbp+0x10,8)
    | 16 => some (s.regs.rsp,8)
    | 18 => some (s.regs.rsp+0x8,8)
    | 20 => some (s.regs.r15+0x5e0,8)
    | 26 => some (s.regs.rsp,8)
    | 28 => some (s.regs.rsp,8)
    | 34 => some (s.regs.r15+0x5e0,8)
    | 41 => some (s.regs.r15+0x5e0,8)
    | 43 => some (s.regs.rsp+0x30,8)
    | 57 => some (s.regs.rsp+0x30,8)
    | 59 => some (s.regs.rsp,8)
    | 60 => some (s.regs.rsp+0x8,8)
    | 62 => some (s.regs.rbp+0x58,8)
    | 65 => some (s.regs.r15+0x508,8)
    | 66 => some (s.regs.rbp+0x168,8)
    | 68 => some (s.regs.r15+s.regs.rcx+0x8,8)
    | 69 => some (s.regs.r15+s.regs.rcx+0x10,8)
    | 76 => some (s.regs.r15+0x5e0,8)
    | 80 => some (s.regs.rsp+0x20,8)
    | 84 => some (s.regs.rsp+0x10,8)
    | 93 => some (s.regs.r15+0x5e0,8)
    | 100 => some (s.regs.r15+0x5e0,8)
    | 102 => some (s.regs.rsp+0x30,8)
    | 108 => some (s.regs.rsp+0x8,8)
    | 110 => some (s.regs.rsp+0x10,8)
    | 114 => some (s.regs.rsp+0x10,8)
    | 115 => some (s.regs.rdi+0x58,8)
    | 127 => some (s.regs.rsp+0x28,8)
    | 128 => some (s.regs.rsp+0x10,8)
    | 129 => some (s.regs.rbp+0x168,8)
    | 131 => some (s.regs.rsp,8)
    | 133 => some (s.regs.rsp,8)
    | 139 => some (s.regs.r15+0x5e0,8)
    | 146 => some (s.regs.r15+0x5e0,8)
    | 148 => some (s.regs.rsp+0x30,8)
    | 153 => some (s.regs.rsp+0x8,8)
    | 155 => some (s.regs.rsp,8)
    | 156 => some (s.regs.rsp,8)
    | 160 => some (s.regs.rsp,8)
    | 165 => some (s.regs.rsp,8)
    | 169 => some (s.regs.rsp,8)
    | 170 => some (s.regs.rsp,8)
    | 171 => some (s.regs.rsp,8)
    | 172 => some (s.regs.rsp,8)
    | 173 => some (s.regs.rsp,8)
    | 174 => some (s.regs.rsp,8)
    | 175 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 0 => some (s.regs.rsp-8,8)
    | 1 => some (s.regs.rsp-8,8)
    | 2 => some (s.regs.rsp-8,8)
    | 3 => some (s.regs.rsp-8,8)
    | 4 => some (s.regs.rsp-8,8)
    | 5 => some (s.regs.rsp-8,8)
    | 13 => some (s.regs.rsp,8)
    | 15 => some (s.regs.rsp+0x8,8)
    | 23 => some (s.regs.rsp-8,8)
    | 26 => some (s.regs.rsp,8)
    | 32 => some (s.regs.rsp+0x20,8)
    | 33 => some (s.regs.rsp+0x28,8)
    | 38 => some (s.regs.rsp-8,8)
    | 49 => some (s.regs.r12+0x10,8)
    | 52 => some (s.regs.rsp+0x28,8)
    | 56 => some (s.regs.rsp-8,8)
    | 58 => some (s.regs.r12+0x18,8)
    | 59 => some (s.regs.rsp,8)
    | 75 => some (s.regs.rsp+0x10,8)
    | 79 => some (s.regs.rsp-8,8)
    | 87 => some (s.regs.rsp+0x10,8)
    | 91 => some (s.regs.rsp+0x20,8)
    | 92 => some (s.regs.rsp+0x28,8)
    | 97 => some (s.regs.rsp-8,8)
    | 109 => some (s.regs.r12+0x10,8)
    | 111 => some (s.regs.r12+0x18,8)
    | 117 => some (s.regs.rsp+0x20,8)
    | 118 => some (s.regs.rsp+0x28,8)
    | 119 => some (s.regs.rsp+0x30,8)
    | 122 => some (s.regs.rsp+0x38,8)
    | 126 => some (s.regs.rsp-8,8)
    | 129 => some (s.regs.rbp+0x168,8)
    | 137 => some (s.regs.rsp+0x20,8)
    | 138 => some (s.regs.rsp+0x28,8)
    | 143 => some (s.regs.rsp-8,8)
    | 154 => some (s.regs.rax+0x10,8)
    | 155 => some (s.regs.rsp,8)
    | 160 => some (s.regs.rsp,8)
    | 164 => some (s.regs.r13,8)
    | 166 => some (s.regs.rbp+0x18,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 176)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t


end Libp2p.QuicEmit.X86_64
