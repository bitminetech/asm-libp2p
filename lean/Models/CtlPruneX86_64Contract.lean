import Requirements.BehaviourPenaltyX86_64Equal
import Models.StreamResetX86_64Contract
import Models.CtlPruneX86_64
import Requirements.CtlPrune
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.CtlPrune.X86_64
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
  ∀ i : Fin 103, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 4 => some (s.regs.rsi,8)
    | 6 => some (s.regs.rsi+8,8)
    | 10 => some (s.regs.rsi+24,8)
    | 12 => some (s.regs.rsp+40,8)
    | 13 => some (s.regs.rsp+48,8)
    | 21 => some (s.regs.rsp+80,8)
    | 24 => some (s.regs.rsp+40,8)
    | 25 => some (s.regs.rsp+48,8)
    | 26 => some (s.regs.rsp+120,8)
    | 31 => some (s.regs.rsp+88,8)
    | 32 => some (s.regs.rsp+96,8)
    | 33 => some (s.regs.rsp+104,8)
    | 40 => some (s.regs.rsp+112,8)
    | 54 => some (s.regs.rsp+64,8)
    | 57 => some (s.regs.rsp+56,8)
    | 58 => some (s.regs.rsp+16,8)
    | 59 => some (s.regs.r10+16,8)
    | 60 => some (s.regs.rsp+24,8)
    | 61 => some (s.regs.rsp+32,8)
    | 64 => some (s.regs.rsi,8)
    | 67 => some (s.regs.rsi+16,8)
    | 74 => some (s.regs.r9+s.regs.rcx,1)
    | 75 => some (s.regs.rdx+s.regs.rcx,1)
    | 85 => some (s.regs.rdi,8)
    | 88 => some (s.regs.rsp+16,8)
    | 92 => some (s.regs.rsp+32,8)
    | 93 => some (s.regs.rsp+16,8)
    | 94 => some (s.regs.rsi+32,8)
    | 95 => some (s.regs.rsp+72,8)
    | 96 => some (s.regs.rdi+16,8)
    | 102 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp+16,8)
    | 2 => some (s.regs.rsp+24,8)
    | 3 => some (s.regs.rsp+32,8)
    | 5 => some (s.regs.rsp+40,8)
    | 7 => some (s.regs.rsp+48,8)
    | 8 => some (s.regs.rsp+56,8)
    | 9 => some (s.regs.rsp+64,8)
    | 11 => some (s.regs.rsp+72,8)
    | 17 => some (s.regs.rsp+80,8)
    | 18 => some (s.regs.rsp+88,8)
    | 20 => some (s.regs.rsp-8,8)
    | 28 => some (s.regs.rsp+40,8)
    | 30 => some (s.regs.rsp+48,8)
    | 39 => some (s.regs.rsp+56,8)
    | 41 => some (s.regs.rsp+64,8)
    | 52 => some (s.regs.rsp+72,8)
    | 84 => some (s.regs.rsp+32,8)
    | 91 => some (s.regs.rsp-8,8)
    | 99 => some (s.regs.rdi+16,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 103)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t


end Libp2p.CtlPrune.X86_64
