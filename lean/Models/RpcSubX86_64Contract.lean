import Requirements.BehaviourPenaltyX86_64Equal
import Models.StreamResetX86_64Contract
import Models.RpcSubX86_64
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.RpcSub.X86_64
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
  ∀ i : Fin 239, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 5 => some (s.regs.rsi,8)
    | 6 => some (s.regs.rdi+1328,8)
    | 12 => some (s.regs.r8,8)
    | 16 => some (s.regs.rsi+8,8)
    | 18 => some (s.regs.rsi+16,8)
    | 25 => some (s.regs.rsp+16,8)
    | 26 => some (s.regs.rsp+56,8)
    | 31 => some (s.regs.rsp+64,8)
    | 35 => some (s.regs.rsp+144,8)
    | 40 => some (s.regs.rsp+56,8)
    | 41 => some (s.regs.rsp+64,8)
    | 42 => some (s.regs.rsp+184,8)
    | 47 => some (s.regs.rsp+152,8)
    | 48 => some (s.regs.rsp+160,8)
    | 49 => some (s.regs.rsp+168,8)
    | 56 => some (s.regs.rsp+176,8)
    | 77 => some (s.regs.rsp+80,8)
    | 81 => some (s.regs.rsp+128,8)
    | 86 => some (s.regs.rsp+16,8)
    | 87 => some (s.regs.rsp+120,8)
    | 91 => some (s.regs.r8,1)
    | 102 => some (s.regs.rsp+16,8)
    | 106 => some (s.regs.rsp+464,8)
    | 109 => some (s.regs.rsp+72,8)
    | 112 => some (s.regs.rsp+16,8)
    | 113 => some (s.regs.rdi+1344,8)
    | 115 => some (s.regs.rdi+1352,8)
    | 119 => some (s.regs.r9,8)
    | 126 => some (s.regs.rsp+16,8)
    | 127 => some (s.regs.rsp+24,8)
    | 128 => some (s.regs.rsi,8)
    | 129 => some (s.regs.rdi+1352,8)
    | 133 => some (s.regs.rdi+1360,8)
    | 139 => some (s.regs.rdi+1344,8)
    | 143 => some (s.regs.r9,8)
    | 145 => some (s.regs.rsp+72,8)
    | 152 => some (s.regs.rsp+32,8)
    | 158 => some (s.regs.rsp+72,8)
    | 161 => some (s.regs.rsp+464,8)
    | 164 => some (s.regs.rsp+104,8)
    | 169 => some (s.regs.rsp+128,8)
    | 171 => some (s.regs.rsp+200,8)
    | 184 => some (s.regs.rsp+128,8)
    | 185 => some (s.regs.r8,1)
    | 192 => some (s.regs.rsp+104,8)
    | 193 => some (s.regs.r8+312,8)
    | 196 => some (s.regs.rsp+96,8)
    | 197 => some (s.regs.r9,8)
    | 199 => some (s.regs.rsp+80,8)
    | 204 => some (s.regs.rsp+96,8)
    | 205 => some (s.regs.rdi,8)
    | 209 => some (s.regs.rsp+104,8)
    | 210 => some (s.regs.rsp+40,8)
    | 211 => some (s.regs.rsp+16,8)
    | 214 => some (s.regs.rsp+96,8)
    | 215 => some (s.regs.rsp+104,8)
    | 216 => some (s.regs.rdi,8)
    | 220 => some (s.regs.rsi+296,8)
    | 225 => some (s.regs.rsi+312,8)
    | 228 => some (s.regs.rsi+8,8)
    | 229 => some (s.regs.rsi+288,8)
    | 238 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp+16,8)
    | 2 => some (s.regs.rsp+24,8)
    | 3 => some (s.regs.rsp+32,8)
    | 4 => some (s.regs.rsp+40,8)
    | 15 => some (s.regs.rsp+48,8)
    | 17 => some (s.regs.rsp+56,8)
    | 19 => some (s.regs.rsp+64,8)
    | 21 => some (s.regs.rsp+72,8)
    | 22 => some (s.regs.rsp+80,8)
    | 23 => some (s.regs.rsp+120,8)
    | 24 => some (s.regs.rsp+128,8)
    | 30 => some (s.regs.rsp+144,8)
    | 32 => some (s.regs.rsp+152,8)
    | 34 => some (s.regs.rsp-8,8)
    | 44 => some (s.regs.rsp+64,8)
    | 46 => some (s.regs.rsp+56,8)
    | 55 => some (s.regs.rsp+120,8)
    | 57 => some (s.regs.rsp+128,8)
    | 66 => some (s.regs.rsp+72,8)
    | 73 => some (s.regs.rsp+80,8)
    | 79 => some (s.regs.rsp+80,8)
    | 90 => some (s.regs.rsp+192,8)
    | 92 => some (s.regs.r9,1)
    | 101 => some (s.regs.rsp-8,8)
    | 105 => some (s.regs.rsp-8,8)
    | 136 => some (s.regs.rsp+96,8)
    | 142 => some (s.regs.rsp+104,8)
    | 151 => some (s.regs.rsp+56,8)
    | 155 => some (s.regs.rsp-8,8)
    | 166 => some (s.regs.r8,8)
    | 168 => some (s.regs.r8+8,8)
    | 170 => some (s.regs.r8+16,8)
    | 172 => some (s.regs.r8+24,8)
    | 176 => some (s.regs.r9,8)
    | 186 => some (s.regs.r9,1)
    | 195 => some (s.regs.r8+312,8)
    | 202 => some (s.regs.r9,8)
    | 213 => some (s.regs.rsp-8,8)
    | 222 => some (s.regs.rsi+296,8)
    | 224 => some (s.regs.rdi,8)
    | 227 => some (s.regs.rsi+312,8)
    | 235 => some (s.regs.rsi,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 239)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t


end Libp2p.RpcSub.X86_64
