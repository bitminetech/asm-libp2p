import Models.RandomBelowX86_64
import Models.RandomBelowGeometry
import Requirements.RandomBlockX86_64Equal

namespace Libp2p.RandomBelow.X86_64

open X86
open Crypto.ARM64.Imported (DataAccess)

def codeAt (base : Val) (imm : Relocation) (m : Mem) : Prop :=
  ∀ i : Nat, i < 83 → m.read (base + word i) = (image imm)[i]!.toBitVec

def operands (i : Instr) (s : Cpu) : Option (List DataAccess) :=
  match i.op with
  | .cmov _ .q _ (.reg _) => some []
  | .call (.rel _) => some [⟨true, s.regs.rsp - 8, 8⟩]
  | _ => Crypto.X86_64.dataAccesses i s

def touches (q : Layout) (i : Nat) : List DataAccess :=
  match i with
  | 1 => [⟨true,q.pack+32,8⟩]
  | 3 => [⟨true,q.pack-8,8⟩]
  | 4 => [⟨false,q.pack+32,8⟩]
  | 5 => [⟨false,q.pack,8⟩]
  | 6 => [⟨false,q.slot,8⟩]
  | 19 => [⟨true,q.slot,8⟩]
  | 21 => [⟨false,q.pack+40,8⟩]
  | _ => []

/-- All instruction fetches come from the loaded bytes. Operand observations
    are evaluated on the machine before that instruction retires. -/
structure Fetched (base : Val) (imm : Relocation) (q : Layout) (i : Nat) (s : Cpu) : Prop where
  inside : i < offsets.length
  pc : s.rip = base + word offsets[i]!
  live : s.ms = none
  loaded : codeAt base imm s.mem
  decoded : decode ((image imm).drop offsets[i]!) = some (instructions imm)[i]!
  observed : operands (instructions imm)[i]! s = some (touches q i)

inductive Segment (base : Val) (imm : Relocation) (q : Layout) (first : Nat) (s : Cpu) :
    Nat → Cpu → Prop where
  | start : Segment base imm q first s first s
  | snoc {i : Nat} {t : Cpu} :
      Segment base imm q first s i t → Fetched base imm q i t →
      Segment base imm q first s (i+1) (step (instructions imm)[i]! t)

def saved (s t : Cpu) : Prop :=
  Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    ∀ i : Fin 6, t.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i)

inductive Rounds (b : Word) (d : Relocation) (q : Layout) (s : Cpu) :
    Nat → Cpu → Prop where
  | start : Rounds b d q s 0 s
  | next {k : Nat} {u v : Cpu} :
      Rounds b d q s k u → Segment b d q 9 u 19 v →
      Rounds b d q s (k+1) v

end Libp2p.RandomBelow.X86_64
