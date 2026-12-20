import Requirements.BehaviourPenaltyX86_64Equal
import Models.StreamResetX86_64Contract
import Models.YamuxFrameX86_64
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.YamuxFrame.X86_64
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
  ∀ i : Fin 262, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 5 => some (s.regs.rsi,8)
    | 8 => some (s.regs.r8+1432,8)
    | 44 => some (s.regs.r8+1440,8)
    | 63 => some (s.regs.rsp+104,8)
    | 68 => some (s.regs.rsp+72,8)
    | 71 => some (s.regs.rsp+48,8)
    | 73 => some (s.regs.rsp+112,8)
    | 81 => some (s.regs.rsp+88,8)
    | 84 => some (s.regs.rsp+16,8)
    | 85 => some (s.regs.rsp+48,8)
    | 87 => some (s.regs.rsp+112,8)
    | 94 => some (s.regs.rsp+16,8)
    | 95 => some (s.regs.rsp+48,8)
    | 97 => some (s.regs.rsp+96,8)
    | 99 => some (s.regs.rsp+88,8)
    | 101 => some (s.regs.rsp+40,8)
    | 102 => some (s.regs.rsp+104,8)
    | 105 => some (s.regs.r9+72,8)
    | 113 => some (s.regs.r9+64,8)
    | 116 => some (s.regs.rsp+88,8)
    | 119 => some (s.regs.rsp+48,8)
    | 123 => some (s.regs.r9,8)
    | 129 => some (s.regs.r8+1480,8)
    | 135 => some (s.regs.rcx+312,8)
    | 137 => some (s.regs.rcx+288,8)
    | 139 => some (s.regs.rsp+48,8)
    | 143 => some (s.regs.r8+1528,8)
    | 145 => some (s.regs.r8+1544,8)
    | 147 => some (s.regs.rcx+24,8)
    | 149 => some (s.regs.rcx+96,8)
    | 151 => some (s.regs.rcx+104,8)
    | 153 => some (s.regs.rcx,8)
    | 159 => some (s.regs.rcx+120,8)
    | 161 => some (s.regs.rdi+1312,8)
    | 169 => some (s.regs.rcx+112,8)
    | 182 => some (s.regs.rcx+32,8)
    | 186 => some (s.regs.rcx+56,8)
    | 191 => some (s.regs.rdi+1328,8)
    | 195 => some (s.regs.r10+80,8)
    | 197 => some (s.regs.r10+88,8)
    | 199 => some (s.regs.r10+72,8)
    | 202 => some (s.regs.rsp+24,8)
    | 207 => some (s.regs.rsp+104,8)
    | 210 => some (s.regs.rsp+40,8)
    | 213 => some (s.regs.rsp+112,8)
    | 217 => some (s.regs.r8+1496,8)
    | 224 => some (s.regs.r8+1504,8)
    | 230 => some (s.regs.r8+1504,8)
    | 239 => some (s.regs.r8+1512,8)
    | 245 => some (s.regs.r8+1512,8)
    | 254 => some (s.regs.rsp+16,8)
    | 255 => some (s.regs.rsp+56,8)
    | 256 => some (s.regs.rsp+24,8)
    | 257 => some (s.regs.rsp+32,8)
    | 261 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp+16,8)
    | 2 => some (s.regs.rsp+24,8)
    | 3 => some (s.regs.rsp+32,8)
    | 4 => some (s.regs.rsp+56,8)
    | 6 => some (s.regs.rsp+48,8)
    | 16 => some (s.regs.rsp+104,8)
    | 25 => some (s.regs.rsp+112,8)
    | 43 => some (s.regs.rsp+72,8)
    | 62 => some (s.regs.rsp+40,8)
    | 72 => some (s.regs.rsp+64,8)
    | 77 => some (s.regs.rsp+80,8)
    | 80 => some (s.regs.rsp-8,8)
    | 88 => some (s.regs.r8+1480,8)
    | 93 => some (s.regs.rsp-8,8)
    | 98 => some (s.regs.r8+1464,8)
    | 109 => some (s.regs.r8+1472,8)
    | 115 => some (s.regs.r9+64,8)
    | 117 => some (s.regs.rsp+64,8)
    | 120 => some (s.regs.rsp+240,8)
    | 122 => some (s.regs.rsp+248,8)
    | 126 => some (s.regs.rsp+224,8)
    | 128 => some (s.regs.rsp+232,8)
    | 133 => some (s.regs.rsp+88,8)
    | 136 => some (s.regs.rsp+72,8)
    | 138 => some (s.regs.rsp+80,8)
    | 140 => some (s.regs.rsp+96,8)
    | 142 => some (s.regs.rsp+104,8)
    | 144 => some (s.regs.rsp+176,8)
    | 146 => some (s.regs.rsp+184,8)
    | 148 => some (s.regs.rsp+128,8)
    | 150 => some (s.regs.rsp+136,8)
    | 152 => some (s.regs.rsp+144,8)
    | 156 => some (s.regs.rsp+152,8)
    | 158 => some (s.regs.rsp+192,8)
    | 160 => some (s.regs.rsp+168,8)
    | 168 => some (s.regs.rsp+104,8)
    | 170 => some (s.regs.rsp+160,8)
    | 172 => some (s.regs.rsp+112,8)
    | 179 => some (s.regs.rsp+112,8)
    | 181 => some (s.regs.rsp+120,8)
    | 193 => some (s.regs.rsp+120,8)
    | 196 => some (s.regs.rsp+200,8)
    | 198 => some (s.regs.rsp+208,8)
    | 200 => some (s.regs.rsp+216,8)
    | 203 => some (s.regs.rsp-8,8)
    | 206 => some (s.regs.r8+1464,8)
    | 211 => some (s.regs.r8+1472,8)
    | 228 => some (s.regs.r8+1504,8)
    | 235 => some (s.regs.r8+1504,8)
    | 243 => some (s.regs.r8+1512,8)
    | 250 => some (s.regs.r8+1512,8)
    | 252 => some (s.regs.r8+1496,8)
    | 258 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 262)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t


end Libp2p.YamuxFrame.X86_64
