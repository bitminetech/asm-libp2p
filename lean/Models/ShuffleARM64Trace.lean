import Models.ShuffleARM64
import Models.ShuffleGeometry
import Requirements.RandomBelowARM64Equal

namespace Libp2p.Shuffle.ARM64
open Arm64
open Crypto.ARM64.Imported (DataAccess dataAccesses nonvolatile returnStable)

def pair (w : Bool) (p : Word) : List DataAccess := [⟨w,p,8⟩,⟨w,p+8,8⟩]

def touches (q : Plan) : Nat → List DataAccess
  | 0 => pair true (q.sp+32)
  | 3 => [⟨false,q.rangePtr,8⟩]
  | 4 => [⟨false,q.rangePtr+8,8⟩]
  | 6 => [⟨true,q.sp+8,8⟩]
  | 7 => [⟨true,q.sp+16,8⟩]
  | 10 => [⟨true,q.sp,8⟩]
  | 12 => [⟨true,q.sp+24,8⟩]
  | 13 => [⟨false,q.sp+8,8⟩]
  | 16 => [⟨false,q.sp,8⟩]
  | 17 => [⟨false,q.sp+16,8⟩]
  | 18 => [⟨false,q.sp+24,8⟩]
  | 19 => [⟨false,q.selected,4⟩]
  | 20 => [⟨false,q.last,4⟩]
  | 21 => [⟨true,q.selected,4⟩]
  | 22 => [⟨true,q.last,4⟩]
  | 26 => pair false (q.sp+32)
  | _ => []

structure Fetched (base : Word) (imm : Relocation) (q : Plan) (i : Nat) (s : State) : Prop where
  inside : i < 28
  pc : s.pc = base + word (4*i)
  live : s.status = .Running
  aligned : s.pc.toNat % 4 = 0
  exec : s.mem.canExec s.pc 4 = true
  loaded : s.mem.read32 s.pc = (words imm)[i]!
  decoded : decode (s.mem.read32 s.pc) = some (instructions imm)[i]!
  observed : dataAccesses (instructions imm)[i]! s = touches q i

abbrev retire (d : Relocation) (i : Nat) (s : State) :=
  execInstWithSvc noSyscalls (instructions d)[i]! s

inductive Segment (base : Word) (imm : Relocation) (q : Plan) (first : Nat) (s : State) :
    Nat → State → Prop where
  | start : Segment base imm q first s first s
  | snoc {i : Nat} {t : State} :
      Segment base imm q first s i t → Fetched base imm q i t →
      Segment base imm q first s (i+1) (retire imm i t)

def kept (s t : State) : Prop :=
  returnStable t = returnStable s ∧ ∀ i : Fin 11, nonvolatile t ⟨i.val, by omega⟩ =
    nonvolatile s ⟨i.val,by omega⟩



end Libp2p.Shuffle.ARM64
