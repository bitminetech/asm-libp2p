import Requirements.BehaviourPenaltyX86_64Equal
import Models.StreamResetX86_64Contract
import Models.ConnTeardownX86_64
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.ConnTeardown.X86_64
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
  ∀ i : Fin 213, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 3 => some (s.regs.rcx,8)
    | 5 => some (s.regs.rsi,8)
    | 7 => some (s.regs.rsi+8,8)
    | 9 => some (s.regs.rsp+16,8)
    | 10 => some (s.regs.rsp+48,8)
    | 12 => some (s.regs.r8+1520,8)
    | 16 => some (s.regs.rdi+1312,8)
    | 22 => some (s.regs.rcx+312,8)
    | 24 => some (s.regs.rcx+288,8)
    | 26 => some (s.regs.rsp+48,8)
    | 30 => some (s.regs.r8+1528,8)
    | 32 => some (s.regs.r8+1544,8)
    | 34 => some (s.regs.r8+1464,8)
    | 36 => some (s.regs.rcx+24,8)
    | 38 => some (s.regs.rcx+96,8)
    | 40 => some (s.regs.rcx+104,8)
    | 42 => some (s.regs.rcx,8)
    | 44 => some (s.regs.rsp+88,8)
    | 53 => some (s.regs.rcx+112,8)
    | 66 => some (s.regs.rcx+32,8)
    | 70 => some (s.regs.rcx+56,8)
    | 75 => some (s.regs.rdi+1328,8)
    | 79 => some (s.regs.r10+80,8)
    | 81 => some (s.regs.r10+88,8)
    | 83 => some (s.regs.r10+72,8)
    | 86 => some (s.regs.rsp+24,8)
    | 89 => some (s.regs.r8+16,8)
    | 95 => some (s.regs.rsp+48,8)
    | 99 => some (s.regs.rdi+1328,8)
    | 103 => some (s.regs.rcx+8,8)
    | 106 => some (s.regs.rdi+1296,8)
    | 113 => some (s.regs.rsp+80,8)
    | 116 => some (s.regs.rsp+16,8)
    | 117 => some (s.regs.rsp+56,8)
    | 118 => some (s.regs.rdi+1296,8)
    | 127 => some (s.regs.rcx+8,8)
    | 129 => some (s.regs.r8+72,8)
    | 133 => some (s.regs.rcx+48,8)
    | 135 => some (s.regs.rcx+56,8)
    | 137 => some (s.regs.rcx+32,8)
    | 142 => some (s.regs.rsp+16,8)
    | 143 => some (s.regs.rsp+32,8)
    | 145 => some (s.regs.rdi+1352,8)
    | 147 => some (s.regs.rsp+64,8)
    | 150 => some (s.regs.rdi+1360,8)
    | 153 => some (s.regs.rdi+1344,8)
    | 155 => some (s.regs.rsp+56,8)
    | 159 => some (s.regs.rsp+24,8)
    | 162 => some (s.regs.r8+8,8)
    | 177 => some (s.regs.rsp+24,8)
    | 182 => some (s.regs.rsp+24,8)
    | 183 => some (s.regs.rcx+8,8)
    | 184 => some (s.regs.rcx+16,8)
    | 188 => some (s.regs.rsp+16,8)
    | 189 => some (s.regs.rsp+48,8)
    | 191 => some (s.regs.r8+24,8)
    | 193 => some (s.regs.rsp+40,8)
    | 195 => some (s.regs.rsp+16,8)
    | 196 => some (s.regs.rsp+48,8)
    | 198 => some (s.regs.r8+128,8)
    | 202 => some (s.regs.rsp+16,8)
    | 203 => some (s.regs.rsp+48,8)
    | 212 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp+16,8)
    | 2 => some (s.regs.rsp+24,8)
    | 4 => some (s.regs.rsp+32,8)
    | 6 => some (s.regs.rsp+40,8)
    | 8 => some (s.regs.rsp+48,8)
    | 15 => some (s.regs.rsp+88,8)
    | 20 => some (s.regs.rsp+64,8)
    | 23 => some (s.regs.rsp+72,8)
    | 25 => some (s.regs.rsp+80,8)
    | 27 => some (s.regs.rsp+96,8)
    | 29 => some (s.regs.rsp+104,8)
    | 31 => some (s.regs.rsp+176,8)
    | 33 => some (s.regs.rsp+184,8)
    | 35 => some (s.regs.rsp+192,8)
    | 37 => some (s.regs.rsp+128,8)
    | 39 => some (s.regs.rsp+136,8)
    | 41 => some (s.regs.rsp+144,8)
    | 46 => some (s.regs.rsp+224,8)
    | 48 => some (s.regs.rsp+152,8)
    | 50 => some (s.regs.rsp+232,8)
    | 52 => some (s.regs.rsp+168,8)
    | 54 => some (s.regs.rsp+160,8)
    | 56 => some (s.regs.rsp+112,8)
    | 63 => some (s.regs.rsp+112,8)
    | 65 => some (s.regs.rsp+120,8)
    | 77 => some (s.regs.rsp+120,8)
    | 80 => some (s.regs.rsp+200,8)
    | 82 => some (s.regs.rsp+208,8)
    | 84 => some (s.regs.rsp+216,8)
    | 87 => some (s.regs.rsp-8,8)
    | 93 => some (s.regs.r8+16,8)
    | 94 => some (s.regs.rsp+64,8)
    | 96 => some (s.regs.rsp+72,8)
    | 102 => some (s.regs.rsp+56,8)
    | 112 => some (s.regs.rsp-8,8)
    | 125 => some (s.regs.r8+8,8)
    | 132 => some (s.regs.r8+72,8)
    | 134 => some (s.regs.r8+96,8)
    | 136 => some (s.regs.r8+104,8)
    | 138 => some (s.regs.r8+112,8)
    | 140 => some (s.regs.rsp-8,8)
    | 144 => some (s.regs.rsp+72,8)
    | 146 => some (s.regs.rsp+80,8)
    | 152 => some (s.regs.rsp+88,8)
    | 154 => some (s.regs.rsp+96,8)
    | 157 => some (s.regs.rsp+104,8)
    | 160 => some (s.regs.rsp-8,8)
    | 172 => some (s.regs.r8+8,8)
    | 174 => some (s.regs.rsp+64,8)
    | 176 => some (s.regs.rsp+72,8)
    | 179 => some (s.regs.rsp-8,8)
    | 192 => some (s.regs.rcx+16,8)
    | 194 => some (s.regs.rcx+24,8)
    | 199 => some (s.regs.rsp+64,8)
    | 201 => some (s.regs.rsp-8,8)
    | 206 => some (s.regs.r8+128,8)
    | 207 => some (s.regs.r8+136,8)
    | 208 => some (s.regs.r8+152,8)
    | 209 => some (s.regs.r8+1624,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 213)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t


end Libp2p.ConnTeardown.X86_64
