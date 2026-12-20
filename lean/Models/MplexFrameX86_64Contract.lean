import Requirements.BehaviourPenaltyX86_64Equal
import Models.StreamResetX86_64Contract
import Models.MplexFrameX86_64
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.MplexFrame.X86_64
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
  ∀ i : Fin 194, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 5 => some (s.regs.rsi,8)
    | 7 => some (s.regs.rsi+16,8)
    | 13 => some (s.regs.rsi+8,8)
    | 17 => some (s.regs.rsi+8,8)
    | 27 => some (s.regs.r8+1520,8)
    | 29 => some (s.regs.rsi+8,8)
    | 37 => some (s.regs.rsp+56,8)
    | 38 => some (s.regs.rsi+8,8)
    | 40 => some (s.regs.rsp+88,8)
    | 45 => some (s.regs.rsp+16,8)
    | 46 => some (s.regs.rsp+48,8)
    | 51 => some (s.regs.rsp+88,8)
    | 54 => some (s.regs.rsp+16,8)
    | 55 => some (s.regs.rsp+48,8)
    | 57 => some (s.regs.rsp+56,8)
    | 58 => some (s.regs.rsi+8,8)
    | 63 => some (s.regs.rsp+72,8)
    | 69 => some (s.regs.rsp+16,8)
    | 73 => some (s.regs.rsp+16,8)
    | 74 => some (s.regs.rsp+48,8)
    | 76 => some (s.regs.rsp+96,8)
    | 78 => some (s.regs.rsp+56,8)
    | 79 => some (s.regs.rsi+8,8)
    | 83 => some (s.regs.rsi+16,8)
    | 95 => some (s.regs.rsi+16,8)
    | 98 => some (s.regs.rsp+88,8)
    | 101 => some (s.regs.rsp+48,8)
    | 105 => some (s.regs.r9,8)
    | 111 => some (s.regs.r8+1480,8)
    | 116 => some (s.regs.rcx+312,8)
    | 118 => some (s.regs.rcx+288,8)
    | 120 => some (s.regs.rsp+48,8)
    | 124 => some (s.regs.r8+1528,8)
    | 126 => some (s.regs.r8+1544,8)
    | 128 => some (s.regs.rcx+24,8)
    | 130 => some (s.regs.rcx+96,8)
    | 132 => some (s.regs.rcx+104,8)
    | 134 => some (s.regs.rcx,8)
    | 140 => some (s.regs.rcx+120,8)
    | 142 => some (s.regs.rdi+1312,8)
    | 150 => some (s.regs.rcx+112,8)
    | 163 => some (s.regs.rcx+32,8)
    | 167 => some (s.regs.rcx+56,8)
    | 172 => some (s.regs.rdi+1328,8)
    | 176 => some (s.regs.r10+80,8)
    | 178 => some (s.regs.r10+88,8)
    | 180 => some (s.regs.r10+72,8)
    | 183 => some (s.regs.rsp+24,8)
    | 186 => some (s.regs.rsp+16,8)
    | 187 => some (s.regs.rsp+56,8)
    | 188 => some (s.regs.rsp+24,8)
    | 189 => some (s.regs.rsp+32,8)
    | 193 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp+16,8)
    | 2 => some (s.regs.rsp+24,8)
    | 3 => some (s.regs.rsp+32,8)
    | 4 => some (s.regs.rsp+56,8)
    | 6 => some (s.regs.rsp+48,8)
    | 22 => some (s.regs.r8+1472,8)
    | 24 => some (s.regs.r8+1464,8)
    | 26 => some (s.regs.r8+1480,8)
    | 28 => some (s.regs.rsp+64,8)
    | 31 => some (s.regs.rsp+72,8)
    | 33 => some (s.regs.rsp+80,8)
    | 36 => some (s.regs.rsp-8,8)
    | 47 => some (s.regs.rsp+64,8)
    | 50 => some (s.regs.rsp-8,8)
    | 60 => some (s.regs.rsp+64,8)
    | 62 => some (s.regs.rsp+72,8)
    | 65 => some (s.regs.rsp-8,8)
    | 72 => some (s.regs.rsp-8,8)
    | 77 => some (s.regs.r8+1464,8)
    | 87 => some (s.regs.r8+1464,8)
    | 94 => some (s.regs.r8+1480,8)
    | 99 => some (s.regs.rsp+64,8)
    | 102 => some (s.regs.rsp+240,8)
    | 104 => some (s.regs.rsp+248,8)
    | 108 => some (s.regs.rsp+224,8)
    | 110 => some (s.regs.rsp+232,8)
    | 114 => some (s.regs.rsp+88,8)
    | 117 => some (s.regs.rsp+72,8)
    | 119 => some (s.regs.rsp+80,8)
    | 121 => some (s.regs.rsp+96,8)
    | 123 => some (s.regs.rsp+104,8)
    | 125 => some (s.regs.rsp+176,8)
    | 127 => some (s.regs.rsp+184,8)
    | 129 => some (s.regs.rsp+128,8)
    | 131 => some (s.regs.rsp+136,8)
    | 133 => some (s.regs.rsp+144,8)
    | 137 => some (s.regs.rsp+152,8)
    | 139 => some (s.regs.rsp+192,8)
    | 141 => some (s.regs.rsp+168,8)
    | 149 => some (s.regs.rsp+104,8)
    | 151 => some (s.regs.rsp+160,8)
    | 153 => some (s.regs.rsp+112,8)
    | 160 => some (s.regs.rsp+112,8)
    | 162 => some (s.regs.rsp+120,8)
    | 174 => some (s.regs.rsp+120,8)
    | 177 => some (s.regs.rsp+200,8)
    | 179 => some (s.regs.rsp+208,8)
    | 181 => some (s.regs.rsp+216,8)
    | 184 => some (s.regs.rsp-8,8)
    | 190 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 194)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t


end Libp2p.MplexFrame.X86_64
