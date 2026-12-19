import Requirements.BehaviourPenaltyX86_64Equal
import Models.StreamResetX86_64Contract
import Models.PeerDownX86_64
import Requirements.MeshRemoveX86_64Equal
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.PeerDown.X86_64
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
  ∀ i : Fin 69, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 4 => some (s.regs.rsi+40,8)
    | 10 => some (s.regs.rsp+64,8)
    | 15 => some (s.regs.rsp+64,8)
    | 16 => some (s.regs.rsp+72,8)
    | 17 => some (s.regs.rdx+16,8)
    | 19 => some (s.regs.rsp+56,8)
    | 20 => some (s.regs.rsi,8)
    | 22 => some (s.regs.rcx,8)
    | 24 => some (s.regs.rsi+16,8)
    | 36 => some (s.regs.rsp+48,8)
    | 37 => some (s.regs.rsp+56,8)
    | 38 => some (s.regs.rsp+72,8)
    | 42 => some (s.regs.rdi+920,8)
    | 43 => some (s.regs.rdi+984,8)
    | 48 => some (s.regs.rsi+8,8)
    | 50 => some (s.regs.rdx,8)
    | 59 => some (s.regs.rsi+16,8)
    | 62 => some (s.regs.rsi+24,8)
    | 68 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp+48,8)
    | 2 => some (s.regs.rsp+56,8)
    | 3 => some (s.regs.rsp+64,8)
    | 6 => some (s.regs.rsp+72,8)
    | 7 => some (s.regs.rsp-8,8)
    | 8 => some (s.regs.rsp,8)
    | 9 => some (s.regs.rsp+8,8)
    | 12 => some (s.regs.rsp-8,8)
    | 23 => some (s.regs.rdx+16,8)
    | 25 => some (s.regs.rdx+24,8)
    | 26 => some (s.regs.rsp,8)
    | 27 => some (s.regs.rsp+8,8)
    | 28 => some (s.regs.rsp+16,8)
    | 29 => some (s.regs.rsp+24,8)
    | 30 => some (s.regs.rsp+32,8)
    | 31 => some (s.regs.rsp+40,8)
    | 35 => some (s.regs.rsp-8,8)
    | 39 => some (s.regs.rdx+8,8)
    | 40 => some (s.regs.rdx+80,8)
    | 41 => some (s.regs.rdx+88,8)
    | 49 => some (s.regs.rdx+152,8)
    | 57 => some (s.regs.rdx,8)
    | 61 => some (s.regs.rsp,8)
    | 65 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 69)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t


end Libp2p.PeerDown.X86_64
