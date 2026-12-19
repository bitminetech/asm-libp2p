import Requirements.BehaviourPenaltyX86_64Equal
import Models.StreamResetX86_64Contract
import Models.GossipPeerDownX86_64
import Requirements.MeshRemoveX86_64Equal
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.GossipPeerDown.X86_64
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
  ∀ i : Fin 61, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 5 => some (s.regs.rsi+16,8)
    | 7 => some (s.regs.rsi+24,8)
    | 10 => some (s.regs.rsi+32,8)
    | 14 => some (s.regs.rsp+24,8)
    | 17 => some (s.regs.rsp+32,8)
    | 18 => some (s.regs.rsp+40,8)
    | 19 => some (s.regs.rsi,8)
    | 22 => some (s.regs.rdi,8)
    | 25 => some (s.regs.rsp+8,8)
    | 26 => some (s.regs.rsp+16,8)
    | 28 => some (s.regs.rsp+32,8)
    | 29 => some (s.regs.rsp+40,8)
    | 30 => some (s.regs.rdi,8)
    | 33 => some (s.regs.rsi+312,8)
    | 38 => some (s.regs.rsi+296,8)
    | 43 => some (s.regs.rsi+8,8)
    | 44 => some (s.regs.rsi+288,8)
    | 54 => some (s.regs.rsp+24,8)
    | 60 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 2 => some (s.regs.rsp+8,8)
    | 4 => some (s.regs.rsp+16,8)
    | 6 => some (s.regs.rsp+24,8)
    | 9 => some (s.regs.rsp+32,8)
    | 12 => some (s.regs.rsp+40,8)
    | 13 => some (s.regs.rsp-8,8)
    | 27 => some (s.regs.rsp-8,8)
    | 35 => some (s.regs.rsi+312,8)
    | 40 => some (s.regs.rsi+296,8)
    | 42 => some (s.regs.rdi,8)
    | 49 => some (s.regs.rsi,8)
    | 52 => some (s.regs.rsp+32,8)
    | 53 => some (s.regs.rsp+40,8)
    | 56 => some (s.regs.rsp+24,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 61)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t


end Libp2p.GossipPeerDown.X86_64
