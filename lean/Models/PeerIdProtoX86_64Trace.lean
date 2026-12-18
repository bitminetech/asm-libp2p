import Models.PeerIdProtoX86_64Entry

namespace Libp2p.PeerIdProto.X86_64

open X86
open Crypto.ARM64.Imported (DataAccess)

def operands (i : Instr) (s : Cpu) : Option (List DataAccess) :=
  match i.op with
  | .call (.rel _) => some [⟨true, s.regs.rsp - 8, 8⟩]
  | _ => Crypto.X86_64.dataAccesses i s

def touches (q : Layout) (i : Nat) : List DataAccess :=
  match i with
  | 1 => [⟨false, q.transcript + 16, 8⟩]
  | 5 | 21 => [⟨true, q.dst, 8⟩]
  | 6 => [⟨false,q.transcript+24,8⟩]
  | 7 => [⟨true,q.dst+8,8⟩]
  | 8 => [⟨false,q.transcript+32,8⟩]
  | 9 => [⟨true,q.dst+16,8⟩]
  | 10 => [⟨false,q.transcript+40,8⟩]
  | 11 => [⟨true,q.dst+24,8⟩]
  | 12 => [⟨false,q.transcript+48,8⟩]
  | 13 => [⟨true,q.dst+32,8⟩]
  | 14 => [⟨false,q.transcript+56,8⟩]
  | 15 => [⟨true,q.dst+40,8⟩]
  | 16 => [⟨false,q.transcript+64,8⟩]
  | 17 => [⟨true,q.dst+48,8⟩]
  | 23 => [⟨true, q.pack - 8, 8⟩]
  | 25 => [⟨false, q.pack + 8, 8⟩]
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

end Libp2p.PeerIdProto.X86_64
