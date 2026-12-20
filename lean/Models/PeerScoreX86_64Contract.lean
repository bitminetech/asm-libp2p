import Requirements.BehaviourPenaltyX86_64Equal
import Models.StreamResetX86_64Contract
import Models.PeerScoreX86_64
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.PeerScore.X86_64
open X86
def bytesAt (p : Word) (n : Nat) (a : Word) := ∃ j : Fin n, a = p + BitVec.ofNat 64 j.val
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q

abbrev ptr (s : Cpu) := s.regs.rdi
abbrev arg (s : Cpu) := s.regs.rsi
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 182, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 10 => some (s.regs.rdx,8)
    | 15 => some (s.regs.r15+920,8)
    | 23 => some (s.regs.rsp+56,8)
    | 26 => some (s.regs.r15+1352,8)
    | 37 => some (s.regs.rsp+72,8)
    | 38 => some (s.regs.rsp+64,8)
    | 39 => some (s.regs.rsp+80,8)
    | 40 => some (s.regs.rsp+88,8)
    | 54 => some (s.regs.rsp+80,8)
    | 55 => some (s.regs.rsp+64,8)
    | 56 => some (s.regs.rsp+72,8)
    | 57 => some (s.regs.rsp+88,8)
    | 60 => some (s.regs.rsp+8,8)
    | 61 => some (s.regs.rsp+16,8)
    | 63 => some (s.regs.r10,8)
    | 65 => some (s.regs.rsp,8)
    | 66 => some (s.regs.r10+8,8)
    | 67 => some (s.regs.r11+16,8)
    | 84 => some (s.regs.r11+24,8)
    | 93 => some (s.regs.r11+8,8)
    | 96 => some (s.regs.r11+88,8)
    | 98 => some (s.regs.r10+32,8)
    | 99 => some (s.regs.r11+72,8)
    | 104 => some (s.regs.r11+56,8)
    | 107 => some (s.regs.r10+24,8)
    | 108 => some (s.regs.r11+32,8)
    | 111 => some (s.regs.r10+40,8)
    | 112 => some (s.regs.r11+104,8)
    | 115 => some (s.regs.r10+48,8)
    | 117 => some (s.regs.r11+120,8)
    | 120 => some (s.regs.r11,8)
    | 122 => some (s.regs.rsp+32,8)
    | 127 => some (s.regs.rsp+32,8)
    | 128 => some (s.regs.r15+1040,8)
    | 132 => some (s.regs.r15+1040,8)
    | 141 => some (s.regs.rbx+120,8)
    | 142 => some (s.regs.r15+992,8)
    | 150 => some (s.regs.rsp+40,8)
    | 151 => some (s.regs.rsp+32,8)
    | 152 => some (s.regs.r15+1008,8)
    | 158 => some (s.regs.r15+1000,8)
    | 161 => some (s.regs.rbx+128,8)
    | 162 => some (s.regs.r15+1024,8)
    | 167 => some (s.regs.r15+1016,8)
    | 175 => some (s.regs.rsp,8)
    | 176 => some (s.regs.rsp,8)
    | 177 => some (s.regs.rsp,8)
    | 178 => some (s.regs.rsp,8)
    | 179 => some (s.regs.rsp,8)
    | 180 => some (s.regs.rsp,8)
    | 181 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 0 => some (s.regs.rsp-8,8)
    | 1 => some (s.regs.rsp-8,8)
    | 2 => some (s.regs.rsp-8,8)
    | 3 => some (s.regs.rsp-8,8)
    | 4 => some (s.regs.rsp-8,8)
    | 5 => some (s.regs.rsp-8,8)
    | 11 => some (s.regs.rsp,8)
    | 14 => some (s.regs.rsp+32,8)
    | 18 => some (s.regs.rsp+48,8)
    | 22 => some (s.regs.rsp-8,8)
    | 30 => some (s.regs.rsp+64,8)
    | 31 => some (s.regs.rsp+80,8)
    | 32 => some (s.regs.rsp+88,8)
    | 36 => some (s.regs.rsp-8,8)
    | 44 => some (s.regs.rsp+8,8)
    | 47 => some (s.regs.rsp+64,8)
    | 48 => some (s.regs.rsp+72,8)
    | 49 => some (s.regs.rsp+88,8)
    | 53 => some (s.regs.rsp-8,8)
    | 59 => some (s.regs.rsp+16,8)
    | 124 => some (s.regs.rsp+32,8)
    | 145 => some (s.regs.rsp+32,8)
    | 149 => some (s.regs.rsp-8,8)
    | 172 => some (s.regs.r14,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 182)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t


end Libp2p.PeerScore.X86_64
