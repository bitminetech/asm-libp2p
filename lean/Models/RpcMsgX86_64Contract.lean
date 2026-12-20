import Requirements.BehaviourPenaltyX86_64Equal
import Models.StreamResetX86_64Contract
import Models.RpcMsgX86_64
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.RpcMsg.X86_64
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
  ∀ i : Fin 250, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 5 => some (s.regs.rsi,8)
    | 6 => some (s.regs.rdi+1328,8)
    | 12 => some (s.regs.r8,8)
    | 16 => some (s.regs.rsi+8,8)
    | 18 => some (s.regs.rsi+16,8)
    | 26 => some (s.regs.rsp+16,8)
    | 27 => some (s.regs.rsp+56,8)
    | 32 => some (s.regs.rsp+64,8)
    | 36 => some (s.regs.rsp+144,8)
    | 41 => some (s.regs.rsp+56,8)
    | 42 => some (s.regs.rsp+64,8)
    | 43 => some (s.regs.rsp+184,8)
    | 48 => some (s.regs.rsp+152,8)
    | 49 => some (s.regs.rsp+160,8)
    | 50 => some (s.regs.rsp+168,8)
    | 57 => some (s.regs.rsp+176,8)
    | 66 => some (s.regs.rsp+176,8)
    | 74 => some (s.regs.rsp+128,8)
    | 79 => some (s.regs.rsp+16,8)
    | 80 => some (s.regs.rsp+120,8)
    | 84 => some (s.regs.r8,1)
    | 95 => some (s.regs.rsp+16,8)
    | 99 => some (s.regs.rsp+464,8)
    | 102 => some (s.regs.rsp+16,8)
    | 103 => some (s.regs.rdi+1344,8)
    | 108 => some (s.regs.r10+8,8)
    | 112 => some (s.regs.rsp+88,8)
    | 115 => some (s.regs.rsp+80,8)
    | 116 => some (s.regs.rdi+696,8)
    | 119 => some (s.regs.rsp+24,8)
    | 120 => some (s.regs.rsi,8)
    | 122 => some (s.regs.rsp+464,8)
    | 129 => some (s.regs.rdi+1424,8)
    | 131 => some (s.regs.rdi+1432,8)
    | 135 => some (s.regs.r9,8)
    | 149 => some (s.regs.rsp+32,8)
    | 150 => some (s.regs.rsi,8)
    | 151 => some (s.regs.rsi+8,8)
    | 152 => some (s.regs.rsi+16,8)
    | 155 => some (s.regs.rsp+128,8)
    | 167 => some (s.regs.rsp+16,8)
    | 171 => some (s.regs.rsp+472,8)
    | 174 => some (s.regs.rsp+16,8)
    | 176 => some (s.regs.rsp+80,8)
    | 179 => some (s.regs.rsp+72,8)
    | 181 => some (s.regs.r8,1)
    | 188 => some (s.regs.rsp+96,8)
    | 189 => some (s.regs.rsp+104,8)
    | 195 => some (s.regs.rsp+24,8)
    | 196 => some (s.regs.rsi,8)
    | 198 => some (s.regs.rsp+464,8)
    | 200 => some (s.regs.rsp+472,8)
    | 202 => some (s.regs.rsp+80,8)
    | 204 => some (s.regs.rsp+40,8)
    | 205 => some (s.regs.rsi,8)
    | 214 => some (s.regs.rsp+32,8)
    | 215 => some (s.regs.rsp+496,8)
    | 217 => some (s.regs.rsp+480,8)
    | 218 => some (s.regs.rsp+488,8)
    | 222 => some (s.regs.rsp+104,8)
    | 224 => some (s.regs.rsp+48,8)
    | 226 => some (s.regs.rsp+472,8)
    | 228 => some (s.regs.rsp+80,8)
    | 230 => some (s.regs.rsp+128,8)
    | 239 => some (s.regs.rsp+128,8)
    | 240 => some (s.regs.r8,1)
    | 249 => some (s.regs.rsp,8)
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
    | 23 => some (s.regs.rsp+88,8)
    | 24 => some (s.regs.rsp+120,8)
    | 25 => some (s.regs.rsp+128,8)
    | 31 => some (s.regs.rsp+144,8)
    | 33 => some (s.regs.rsp+152,8)
    | 35 => some (s.regs.rsp-8,8)
    | 45 => some (s.regs.rsp+64,8)
    | 47 => some (s.regs.rsp+56,8)
    | 56 => some (s.regs.rsp+120,8)
    | 58 => some (s.regs.rsp+128,8)
    | 65 => some (s.regs.rsp+72,8)
    | 67 => some (s.regs.rsp+80,8)
    | 72 => some (s.regs.rsp+88,8)
    | 83 => some (s.regs.rsp+192,8)
    | 85 => some (s.regs.r9,1)
    | 94 => some (s.regs.rsp-8,8)
    | 98 => some (s.regs.rsp-8,8)
    | 121 => some (s.regs.rsp+96,8)
    | 123 => some (s.regs.rsp+104,8)
    | 125 => some (s.regs.rsp+112,8)
    | 127 => some (s.regs.rsp-8,8)
    | 144 => some (s.regs.rsp+96,8)
    | 148 => some (s.regs.rsp+104,8)
    | 163 => some (s.regs.rsp+480,8)
    | 164 => some (s.regs.rsp+488,8)
    | 166 => some (s.regs.rsp+496,8)
    | 170 => some (s.regs.rsp-8,8)
    | 182 => some (s.regs.r9,1)
    | 194 => some (s.regs.r8,8)
    | 197 => some (s.regs.r8+8,8)
    | 199 => some (s.regs.r8+16,8)
    | 201 => some (s.regs.r8+24,8)
    | 203 => some (s.regs.r8+32,8)
    | 206 => some (s.regs.r8+40,8)
    | 208 => some (s.regs.r8+48,8)
    | 209 => some (s.regs.r8+56,8)
    | 210 => some (s.regs.r8+64,8)
    | 211 => some (s.regs.r8+72,8)
    | 212 => some (s.regs.r8+80,8)
    | 213 => some (s.regs.r8+88,8)
    | 216 => some (s.regs.rsi+16,8)
    | 219 => some (s.regs.r8,8)
    | 221 => some (s.regs.r8+8,8)
    | 223 => some (s.regs.r8+16,8)
    | 225 => some (s.regs.r8+24,8)
    | 227 => some (s.regs.r8+32,8)
    | 229 => some (s.regs.r8+40,8)
    | 231 => some (s.regs.r8+48,8)
    | 235 => some (s.regs.r10,8)
    | 241 => some (s.regs.r9,1)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 250)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t


end Libp2p.RpcMsg.X86_64
