import Models.YamuxEmitX86_64
import Requirements.YamuxEmit
import Requirements.PeerReleaseX86_64Equal

set_option maxRecDepth 10000
namespace Libp2p.YamuxEmit.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
abbrev ptr (s : Cpu) := s.regs.rdi
def frame (s : Cpu) := s.regs.rsp-152
def link (s : Cpu) := frame s-8
abbrev arg (s : Cpu) := s.regs.rsi
abbrev dst (s : Cpu) := s.regs.rdx
abbrev receipt (s : Cpu) := s.regs.rcx
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 231, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 9 => some (s.regs.rsi,8)
    | 10 => some (s.regs.rsi+0x8,8)
    | 13 => some (s.regs.rsi+0x10,8)
    | 16 => some (s.regs.rsi+0x18,8)
    | 18 => some (s.regs.rbp+0x18,8)
    | 20 => some (s.regs.rbp+0x10,8)
    | 22 => some (s.regs.rsp,8)
    | 31 => some (s.regs.rsp+0x8,8)
    | 44 => some (s.regs.rsp+0x50,8)
    | 45 => some (s.regs.rsp+0x40,8)
    | 47 => some (s.regs.rsp+0x48,4)
    | 51 => some (s.regs.rsp,8)
    | 53 => some (s.regs.rsp,8)
    | 59 => some (s.regs.rsp,8)
    | 68 => some (s.regs.rsp+0x8,8)
    | 81 => some (s.regs.rsp+0x50,8)
    | 82 => some (s.regs.rsp+0x40,8)
    | 84 => some (s.regs.rsp+0x48,4)
    | 88 => some (s.regs.rsp,8)
    | 90 => some (s.regs.rbx+0x600,8)
    | 91 => some (s.regs.rsp,8)
    | 92 => some (s.regs.rbp+0x50,8)
    | 102 => some (s.regs.rsp+0x8,8)
    | 114 => some (s.regs.rsp+0x50,8)
    | 115 => some (s.regs.rsp+0x40,8)
    | 117 => some (s.regs.rsp+0x48,4)
    | 121 => some (s.regs.rbp+0x50,8)
    | 122 => some (s.regs.rbp+0x48,8)
    | 124 => some (s.regs.rbp+0x58,8)
    | 126 => some (s.regs.rbp+0x40,8)
    | 139 => some (s.regs.rdi+0x58,8)
    | 151 => some (s.regs.rsp+0x28,8)
    | 157 => some (s.regs.rsp+0x8,8)
    | 169 => some (s.regs.rsp+0x50,8)
    | 170 => some (s.regs.rsp+0x40,8)
    | 172 => some (s.regs.rsp+0x48,4)
    | 175 => some (s.regs.rsp+0x10,8)
    | 177 => some (s.regs.rsp+0x10,8)
    | 178 => some (s.regs.rbp+0x40,8)
    | 180 => some (s.regs.rsp,8)
    | 192 => some (s.regs.rsp+0x8,8)
    | 205 => some (s.regs.rsp+0x50,8)
    | 206 => some (s.regs.rsp+0x40,8)
    | 208 => some (s.regs.rsp+0x48,4)
    | 212 => some (s.regs.rsp,8)
    | 213 => some (s.regs.rsp,8)
    | 217 => some (s.regs.rsp,8)
    | 218 => some (s.regs.rsp,8)
    | 220 => some (s.regs.rsp+0x18,8)
    | 224 => some (s.regs.rsp,8)
    | 225 => some (s.regs.rsp,8)
    | 226 => some (s.regs.rsp,8)
    | 227 => some (s.regs.rsp,8)
    | 228 => some (s.regs.rsp,8)
    | 229 => some (s.regs.rsp,8)
    | 230 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 0 => some (s.regs.rsp-8,8)
    | 1 => some (s.regs.rsp-8,8)
    | 2 => some (s.regs.rsp-8,8)
    | 3 => some (s.regs.rsp-8,8)
    | 4 => some (s.regs.rsp-8,8)
    | 5 => some (s.regs.rsp-8,8)
    | 15 => some (s.regs.rsp+0x18,8)
    | 19 => some (s.regs.rsp,8)
    | 21 => some (s.regs.rsp+0x8,8)
    | 33 => some (s.regs.rsp+0x20,8)
    | 34 => some (s.regs.rsp+0x28,8)
    | 35 => some (s.regs.rsp+0x30,8)
    | 36 => some (s.regs.rsp+0x38,8)
    | 37 => some (s.regs.rsp+0x50,8)
    | 43 => some (s.regs.rsp-8,8)
    | 46 => some (s.regs.rax,8)
    | 48 => some (s.regs.rax+0x8,4)
    | 51 => some (s.regs.rsp,8)
    | 70 => some (s.regs.rsp+0x20,8)
    | 71 => some (s.regs.rsp+0x28,8)
    | 72 => some (s.regs.rsp+0x30,8)
    | 73 => some (s.regs.rsp+0x38,8)
    | 74 => some (s.regs.rsp+0x50,8)
    | 80 => some (s.regs.rsp-8,8)
    | 83 => some (s.regs.rax,8)
    | 85 => some (s.regs.rax+0x8,4)
    | 90 => some (s.regs.rbx+0x600,8)
    | 91 => some (s.regs.rsp,8)
    | 103 => some (s.regs.rsp+0x20,8)
    | 104 => some (s.regs.rsp+0x28,8)
    | 105 => some (s.regs.rsp+0x30,8)
    | 106 => some (s.regs.rsp+0x38,8)
    | 107 => some (s.regs.rsp+0x50,8)
    | 113 => some (s.regs.rsp-8,8)
    | 116 => some (s.regs.rax,8)
    | 118 => some (s.regs.rax+0x8,4)
    | 122 => some (s.regs.rbp+0x48,8)
    | 123 => some (s.regs.rbp+0x50,8)
    | 141 => some (s.regs.rsp+0x20,8)
    | 142 => some (s.regs.rsp+0x28,8)
    | 143 => some (s.regs.rsp+0x30,8)
    | 146 => some (s.regs.rsp+0x38,8)
    | 150 => some (s.regs.rsp-8,8)
    | 152 => some (s.regs.rsp+0x10,8)
    | 158 => some (s.regs.rsp+0x20,8)
    | 159 => some (s.regs.rsp+0x28,8)
    | 160 => some (s.regs.rsp+0x30,8)
    | 161 => some (s.regs.rsp+0x38,8)
    | 162 => some (s.regs.rsp+0x50,8)
    | 168 => some (s.regs.rsp-8,8)
    | 171 => some (s.regs.rax,8)
    | 173 => some (s.regs.rax+0x8,4)
    | 178 => some (s.regs.rbp+0x40,8)
    | 194 => some (s.regs.rsp+0x20,8)
    | 195 => some (s.regs.rsp+0x28,8)
    | 196 => some (s.regs.rsp+0x30,8)
    | 197 => some (s.regs.rsp+0x38,8)
    | 198 => some (s.regs.rsp+0x50,8)
    | 204 => some (s.regs.rsp-8,8)
    | 207 => some (s.regs.rax,8)
    | 209 => some (s.regs.rax+0x8,4)
    | 212 => some (s.regs.rsp,8)
    | 217 => some (s.regs.rsp,8)
    | 219 => some (s.regs.rbp+0x18,8)
    | 221 => some (s.regs.r14,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 231)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t


end Libp2p.YamuxEmit.X86_64
