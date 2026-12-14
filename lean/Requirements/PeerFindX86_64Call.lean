import Models.PeerFindX86_64
import Requirements.ByteComparisonX86_64Equal

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation)

def observe (s : Cpu) (instruction : Instr) : Observation :=
  let pc := s.rip
  let next := pc + BitVec.ofNat 64 instruction.len
  match instruction.op with
  | .push width _ => ⟨pc, instruction.len, none, some (s.regs.rsp - BitVec.ofNat 64 width.bytes, width.bytes)⟩
  | .pop width _ => ⟨pc, instruction.len, some (s.regs.rsp, width.bytes), none⟩
  | .call _ => ⟨pc, instruction.len, none, some (s.regs.rsp - 8, 8)⟩
  | .bin .cmp width (.mem operand) _ => ⟨pc, instruction.len, some (operand.addr s next, width.bytes), none⟩
  | _ => VarintPut.X86_64.observe s instruction

inductive Run (base : Val) : List Observation → Cpu → Cpu → Prop
  | done (s : Cpu) : Run base [] s s
  | wrapper {s t : Cpu} {tail : List Observation} (i : Fin offsets.length)
      (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (loaded : fetch base s = some instructions[i.val]!)
      (rest : Run base tail (step instructions[i.val]! s) t) :
      Run base (observe s instructions[i.val]! :: tail) s t
  | comparator {s t final : Cpu} {events tail : List Observation} {returnPC : Val}
      (inner : ByteComparison.X86_64.FirstReturn (compareAt base) returnPC events s t)
      (rest : Run base tail t final) :
      Run base (events ++ tail) s final

end Libp2p.PeerFind.X86_64
