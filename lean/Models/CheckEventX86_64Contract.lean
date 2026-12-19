import Requirements.BehaviourPenaltyX86_64Equal
import Models.StreamResetX86_64Contract
import Models.CheckEventX86_64
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.CheckEvent.X86_64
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
  ∀ i : Fin 323, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 1 => some (s.regs.rsi,8)
    | 4 => some (s.regs.rdi,8)
    | 13 => some (s.regs.rdi+8,8)
    | 31 => some (s.regs.rdi+24,8)
    | 53 => some (s.regs.rdi+56,8)
    | 56 => some (s.regs.rdi+112,8)
    | 61 => some (s.regs.rdx+1520,8)
    | 72 => some (s.regs.rdi+32,8)
    | 83 => some (s.regs.r10,8)
    | 90 => some (s.regs.rsi,1)
    | 107 => some (s.regs.rdi+24,8)
    | 121 => some (s.regs.rdi+16,8)
    | 133 => some (s.regs.rdi+16,8)
    | 147 => some (s.regs.rdi+16,8)
    | 152 => some (s.regs.rdi+56,8)
    | 163 => some (s.regs.rdx+696,8)
    | 164 => some (s.regs.rdi+64,8)
    | 174 => some (s.regs.rdi+24,8)
    | 184 => some (s.regs.rdi+24,8)
    | 199 => some (s.regs.rdi+16,8)
    | 213 => some (s.regs.rdi+16,8)
    | 218 => some (s.regs.rdx+1216,8)
    | 221 => some (s.regs.rdi+24,8)
    | 233 => some (s.regs.rdi+16,8)
    | 247 => some (s.regs.rdi+24,8)
    | 256 => some (s.regs.rdx+688,8)
    | 259 => some (s.regs.rdi+32,8)
    | 266 => some (s.regs.rdi+40,8)
    | 273 => some (s.regs.rdi+48,8)
    | 283 => some (s.regs.rdi+24,8)
    | 288 => some (s.regs.rdi+32,8)
    | 302 => some (s.regs.rdx+1520,8)
    | 307 => some (s.regs.rdi+56,8)
    | 322 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 320 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 323)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t


end Libp2p.CheckEvent.X86_64
