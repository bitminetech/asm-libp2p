import Requirements.DecayX86_64Equal
import Models.ScoreDecayX86_64
import Requirements.ScoreDecay
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.ScoreDecay.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
abbrev ptr (s : Cpu) := s.regs.rdi
def frame (s : Cpu) := s.regs.rsp-24
def link (s : Cpu) := frame s-8
def firstPush (s : Cpu) := write s.mem (s.regs.rsp-8) s.regs.rbx
def pair (s : Cpu) := write (firstPush s) (s.regs.rsp-16) s.regs.rbp
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 66, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 4 => some (s.regs.r8+1328,8)
    | 6 => some (s.regs.r8+1336,8)
    | 7 => some (s.regs.r8+1360,8)
    | 11 => some (s.regs.r9,8)
    | 15 => some (s.regs.r8+1344,8)
    | 17 => some (s.regs.r8+1352,8)
    | 20 => some (s.regs.r11,8)
    | 23 => some (s.regs.r11+8,8)
    | 27 => some (s.regs.r8+920,8)
    | 55 => some (s.regs.r8+1352,8)
    | 63 => some (s.regs.rsp,8)
    | 64 => some (s.regs.rsp,8)
    | 65 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 0 | 1 | 33 | 37 | 41 | 45 | 53 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 66)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t


end Libp2p.ScoreDecay.X86_64
