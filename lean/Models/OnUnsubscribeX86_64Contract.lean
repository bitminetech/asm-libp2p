import Requirements.BehaviourPenaltyX86_64Equal
import Models.StreamResetX86_64Contract
import Models.OnUnsubscribeX86_64
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.OnUnsubscribe.X86_64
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
  ∀ i : Fin 97, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 3 => some (s.regs.rdi+16,8)
    | 5 => some (s.regs.rsi+1352,8)
    | 6 => some (s.regs.rsi+1344,8)
    | 10 => some (s.regs.rsi,8)
    | 13 => some (s.regs.rsi+16,8)
    | 20 => some (s.regs.r9+s.regs.rcx,1)
    | 21 => some (s.regs.rdx+s.regs.rcx,1)
    | 30 => some (s.regs.rsi+8,8)
    | 37 => some (s.regs.rsp+16,8)
    | 40 => some (s.regs.r8+1328,8)
    | 42 => some (s.regs.r8+1336,8)
    | 44 => some (s.regs.r8+1352,8)
    | 47 => some (s.regs.r8+1360,8)
    | 51 => some (s.regs.rsp+112,8)
    | 52 => some (s.regs.rdx,8)
    | 54 => some (s.regs.r8+840,8)
    | 59 => some (s.regs.rdi,8)
    | 65 => some (s.regs.rsp+16,8)
    | 68 => some (s.regs.rsp+32,8)
    | 69 => some (s.regs.rsp+24,8)
    | 71 => some (s.regs.rsp+16,8)
    | 74 => some (s.regs.rsp+32,8)
    | 75 => some (s.regs.rsp+48,8)
    | 76 => some (s.regs.rsp+80,8)
    | 77 => some (s.regs.rsp+40,8)
    | 84 => some (s.regs.rsp+16,8)
    | 87 => some (s.regs.rsp+24,8)
    | 88 => some (s.regs.rdi+8,8)
    | 89 => some (s.regs.rdi+312,8)
    | 90 => some (s.regs.rdi+288,8)
    | 91 => some (s.regs.rdi+296,8)
    | 96 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp+16,8)
    | 2 => some (s.regs.rsp+112,8)
    | 34 => some (s.regs.rsi+8,8)
    | 35 => some (s.regs.rsp+24,8)
    | 36 => some (s.regs.rsp+88,8)
    | 39 => some (s.regs.rsp+72,8)
    | 41 => some (s.regs.rsp+56,8)
    | 43 => some (s.regs.rsp+64,8)
    | 46 => some (s.regs.rsp+40,8)
    | 53 => some (s.regs.rsp+96,8)
    | 55 => some (s.regs.rsp+104,8)
    | 62 => some (s.regs.rsp+32,8)
    | 63 => some (s.regs.rsp+48,8)
    | 64 => some (s.regs.rsp+80,8)
    | 67 => some (s.regs.rsp-8,8)
    | 73 => some (s.regs.rsp-8,8)
    | 81 => some (s.regs.rsp+80,8)
    | 82 => some (s.regs.rsp+88,8)
    | 83 => some (s.regs.rsp+96,8)
    | 86 => some (s.regs.rsp-8,8)
    | 93 => some (s.regs.rdi,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 97)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t


end Libp2p.OnUnsubscribe.X86_64
