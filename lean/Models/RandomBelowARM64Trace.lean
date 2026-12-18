import Models.RandomBelowARM64
import Models.RandomBelowGeometry
import Requirements.RandomBlockARM64Equal

namespace Libp2p.RandomBelow.ARM64
open Arm64
open Crypto.ARM64.Imported (DataAccess dataAccesses nonvolatile returnStable)

def pair (w : Bool) (p : Word) : List DataAccess := [⟨w,p,8⟩,⟨w,p+8,8⟩]

def touches (q : Layout) : Nat → List DataAccess
  | 0 => pair true (q.pack+48)
  | 3 => [⟨true,q.pack+32,8⟩]
  | 6 => [⟨false,q.pack+32,8⟩]
  | 7 => [⟨false,q.pack,8⟩]
  | 8 => [⟨false,q.slot,8⟩]
  | 19 => [⟨true,q.slot,8⟩]
  | 21 => pair false (q.pack+48)
  | _ => []

structure Fetched (base : Word) (imm : Relocation) (q : Layout) (i : Nat) (s : State) : Prop where
  inside : i < 23
  pc : s.pc = base + word (4*i)
  live : s.status = .Running
  aligned : s.pc.toNat % 4 = 0
  exec : s.mem.canExec s.pc 4 = true
  loaded : s.mem.read32 s.pc = (words imm)[i]!
  decoded : decode (s.mem.read32 s.pc) = some (instructions imm)[i]!
  observed : dataAccesses (instructions imm)[i]! s = touches q i

abbrev retire (d : Relocation) (i : Nat) (s : State) :=
  execInstWithSvc noSyscalls (instructions d)[i]! s

inductive Segment (base : Word) (imm : Relocation) (q : Layout) (first : Nat) (s : State) :
    Nat → State → Prop where
  | start : Segment base imm q first s first s
  | snoc {i : Nat} {t : State} :
      Segment base imm q first s i t → Fetched base imm q i t →
      Segment base imm q first s (i+1) (retire imm i t)

def kept (s t : State) : Prop :=
  returnStable t = returnStable s ∧ ∀ i : Fin 11, nonvolatile t ⟨i.val, by omega⟩ =
    nonvolatile s ⟨i.val,by omega⟩


inductive Rounds (b : Word) (d : Relocation) (q : Layout) (s : State) :
    Nat → State → Prop where
  | start : Rounds b d q s 0 s
  | next {k : Nat} {u v : State} :
      Rounds b d q s k u → Segment b d q 11 u 19 v →
      Rounds b d q s (k+1) v

end Libp2p.RandomBelow.ARM64
