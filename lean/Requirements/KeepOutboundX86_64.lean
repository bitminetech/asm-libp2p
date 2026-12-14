import Models.KeepOutboundX86_64
import Requirements.ListOutboundX86_64
import Models.VarintLengthX86_64Trace
import Reference.KeepOutbound

namespace Libp2p.KeepOutbound.X86_64
open X86

abbrev Event := ListOutbound.X86_64.Event

def observe (s : Cpu) (instruction : Instr) : Event :=
  let pc := s.rip + BitVec.ofNat 64 instruction.len
  let access write size operand := YamuxHeader.X86_64.operandAccess write size s pc operand
  (s.rip, match instruction.op with
    | .mov size dst src => access false size src ++ access true size dst
    | .cmov _ size _ src => access false size src
    | .bin op size dst src =>
      access false size dst ++ access false size src ++
        (match op with | .cmp | .test => [] | _ => access true size dst)
    | .un _ size dst => access false size dst ++ access true size dst
    | .push size src =>
      access false size src ++ [(true, s.regs.rsp - BitVec.ofNat 64 size.bytes, size.bytes)]
    | .pop size dst => [(false, s.regs.rsp, size.bytes)] ++ access true size dst
    | .call _ => [(true, s.regs.rsp - 8, 8)]
    | .ret => [(false, s.regs.rsp, 8)]
    | _ => [])

inductive Retires (base : Val) : List Event → Cpu → Cpu → Prop where
  | done (s : Cpu) : Retires base [] s s
  | body {e trace s t u} {instruction : Instr}
      (index : Fin offsets.length)
      (pc : s.rip = base + BitVec.ofNat 64 offsets[index.val]!)
      (ident : instructions[index.val]! = instruction)
      (running : s.ms = none)
      (fetched : fetch base s = some instruction)
      (effect : step instruction s = t)
      (observation : observe s instruction = e)
      (tail : Retires base trace t u) :
      Retires base (e :: trace) s u
  | lookup {e trace s t u}
      (retired : ListOutbound.X86_64.ObservedStep (outboundBase base) s t e)
      (tail : Retires base trace t u) :
      Retires base (e :: trace) s u

end Libp2p.KeepOutbound.X86_64
