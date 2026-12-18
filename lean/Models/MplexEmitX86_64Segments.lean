import Models.MplexEmitX86_64
import Requirements.MplexEmit
import Requirements.PeerReleaseX86_64Equal

set_option maxRecDepth 10000
namespace Libp2p.MplexEmit.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
abbrev ptr (s : Cpu) := s.regs.rdi
def frame (s : Cpu) := s.regs.rsp-200
def link (s : Cpu) := frame s-8
abbrev arg (s : Cpu) := s.regs.rsi
abbrev dst (s : Cpu) := s.regs.rdx
abbrev receipt (s : Cpu) := s.regs.rcx
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 166, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 9 => some (s.regs.rsi+0x8,8)
    | 11 => some (s.regs.rsi+0x10,8)
    | 14 => some (s.regs.rsi+0x18,8)
    | 16 => some (s.regs.rbp+0x18,8)
    | 18 => some (s.regs.rbp+0x10,8)
    | 38 => some (s.regs.rsp+0x8,8)
    | 50 => some (s.regs.rbp+0x58,8)
    | 59 => some (s.regs.rax+0x8,8)
    | 60 => some (s.regs.rax+0x10,8)
    | 64 => some (s.regs.rsp,8)
    | 69 => some (s.regs.rsp,8)
    | 83 => some (s.regs.rsp,8)
    | 88 => some (s.regs.rsp,8)
    | 90 => some (s.regs.rsp+0x8,8)
    | 92 => some (s.regs.rsp+0x10,8)
    | 93 => some (s.regs.rsp+0x18,8)
    | 99 => some (s.regs.rsp+0x50,8)
    | 101 => some (s.regs.rsi,1)
    | 107 => some (s.regs.rsp+0x68,8)
    | 109 => some (s.regs.rsi,1)
    | 115 => some (s.regs.rsp+0x10,8)
    | 122 => some (s.regs.rsp,8)
    | 124 => some (s.regs.rsp+0x18,8)
    | 126 => some (s.regs.rsp+s.regs.rcx+0x20,1)
    | 131 => some (s.regs.rsp,8)
    | 135 => some (s.regs.rsp+0x18,8)
    | 136 => some (s.regs.rdi+0x58,8)
    | 148 => some (s.regs.rsp+0x48,8)
    | 151 => some (s.regs.rsp,8)
    | 153 => some (s.regs.rsp,8)
    | 159 => some (s.regs.rsp,8)
    | 160 => some (s.regs.rsp,8)
    | 161 => some (s.regs.rsp,8)
    | 162 => some (s.regs.rsp,8)
    | 163 => some (s.regs.rsp,8)
    | 164 => some (s.regs.rsp,8)
    | 165 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 0 => some (s.regs.rsp-8,8)
    | 1 => some (s.regs.rsp-8,8)
    | 2 => some (s.regs.rsp-8,8)
    | 3 => some (s.regs.rsp-8,8)
    | 4 => some (s.regs.rsp-8,8)
    | 5 => some (s.regs.rsp-8,8)
    | 17 => some (s.regs.rsp,8)
    | 19 => some (s.regs.rsp+0x8,8)
    | 28 => some (s.regs.rsp+0x10,8)
    | 29 => some (s.regs.rsp+0x18,8)
    | 37 => some (s.regs.rsp+0x10,8)
    | 44 => some (s.regs.rsp+s.regs.r8+0x20,1)
    | 48 => some (s.regs.rsp+0x18,8)
    | 63 => some (s.regs.rsp+0x18,8)
    | 67 => some (s.regs.rsp+0x10,8)
    | 80 => some (s.regs.rsp+0x10,8)
    | 81 => some (s.regs.rsp+0x18,8)
    | 88 => some (s.regs.rsp,8)
    | 94 => some (s.regs.rsp+0x40,8)
    | 95 => some (s.regs.rsp+0x48,8)
    | 98 => some (s.regs.rsp-8,8)
    | 102 => some (s.regs.r12,1)
    | 110 => some (s.regs.r12,1)
    | 122 => some (s.regs.rsp,8)
    | 127 => some (s.regs.r12,1)
    | 131 => some (s.regs.rsp,8)
    | 138 => some (s.regs.rsp+0x40,8)
    | 139 => some (s.regs.rsp+0x48,8)
    | 140 => some (s.regs.rsp+0x50,8)
    | 143 => some (s.regs.rsp+0x58,8)
    | 147 => some (s.regs.rsp-8,8)
    | 151 => some (s.regs.rsp,8)
    | 154 => some (s.regs.rbp+0x18,8)
    | 156 => some (s.regs.r14,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 166)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t


end Libp2p.MplexEmit.X86_64
