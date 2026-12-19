import Models.ShuffleX86_64
import Models.ShuffleGeometry
import Requirements.RandomBelowX86_64Equal

namespace Libp2p.Shuffle.X86_64

open X86
open Crypto.ARM64.Imported (DataAccess)

def codeAt (base : Val) (imm : Relocation) (m : Mem) : Prop :=
  ∀ i : Nat, i < 101 → m.read (base + word i) = (image imm)[i]!.toBitVec

def operands (i : Instr) (s : Cpu) : Option (List DataAccess) :=
  match i.op with
  | .call (.rel _) => some [⟨true, s.regs.rsp - 8, 8⟩]
  | _ => Crypto.X86_64.dataAccesses i s

def touches (q : Plan) (i : Nat) : List DataAccess :=
  match i with
  | 1 => [⟨false,q.rangePtr,8⟩]
  | 2 => [⟨false,q.rangePtr+8,8⟩]
  | 4 => [⟨true,q.sp+8,8⟩]
  | 5 => [⟨true,q.sp+16,8⟩]
  | 8 => [⟨true,q.sp,8⟩]
  | 10 => [⟨true,q.sp+24,8⟩]
  | 11 => [⟨false,q.sp+8,8⟩]
  | 13 => [⟨true,q.sp-8,8⟩]
  | 14 => [⟨false,q.sp,8⟩]
  | 15 => [⟨false,q.sp+16,8⟩]
  | 16 => [⟨false,q.sp+24,8⟩]
  | 17 => [⟨false,q.selected,4⟩]
  | 18 => [⟨false,q.last,4⟩]
  | 19 => [⟨true,q.selected,4⟩]
  | 20 => [⟨true,q.last,4⟩]
  | 24 => [⟨false,q.sp+40,8⟩]
  | _ => []

/-- All instruction fetches come from the loaded bytes. Operand observations
    are evaluated on the machine before that instruction retires. -/
structure Fetched (base : Val) (imm : Relocation) (q : Plan) (i : Nat) (s : Cpu) : Prop where
  inside : i < offsets.length
  pc : s.rip = base + word offsets[i]!
  live : s.ms = none
  loaded : codeAt base imm s.mem
  decoded : decode ((image imm).drop offsets[i]!) = some (instructions imm)[i]!
  observed : operands (instructions imm)[i]! s = some (touches q i)

inductive Segment (base : Val) (imm : Relocation) (q : Plan) (first : Nat) (s : Cpu) :
    Nat → Cpu → Prop where
  | start : Segment base imm q first s first s
  | snoc {i : Nat} {t : Cpu} :
      Segment base imm q first s i t → Fetched base imm q i t →
      Segment base imm q first s (i+1) (step (instructions imm)[i]! t)

def saved (s t : Cpu) : Prop :=
  Crypto.X86_64.platformState t = Crypto.X86_64.platformState s ∧
    ∀ i : Fin 6, t.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i)


end Libp2p.Shuffle.X86_64
