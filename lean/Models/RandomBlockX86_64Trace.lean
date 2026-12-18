import Models.RandomBlockX86_64Entry

namespace Libp2p.RandomBlock.X86_64

open X86
open Crypto.ARM64.Imported (DataAccess)

def operands (i : Instr) (s : Cpu) : Option (List DataAccess) :=
  match i.op with
  | .call (.rel _) => some [⟨true, s.regs.rsp - 8, 8⟩]
  | _ => Crypto.X86_64.dataAccesses i s

def touches (q : Layout) (i : Nat) : List DataAccess :=
  match i with
  | 0 | 14 | 16 | 18 => []
  | 1 | 2 | 3 => [⟨true, q.pack + word (8*(i-1)), 8⟩]
  | 15 => [⟨true, q.drbg + 32, 8⟩]
  | 17 => [⟨true, q.pack - 8, 8⟩]
  | 19 => [⟨false, q.pack + 72, 8⟩]
  | _ =>
    let j := (i - 4) / 2
    if i % 2 = 0 then [⟨false, q.drbg + word (8*j), 8⟩]
    else [⟨true, q.pack + word (24 + 8*j), 8⟩]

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

end Libp2p.RandomBlock.X86_64
