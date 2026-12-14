import Models.KeepOutboundX86_64
import Proofs.ListOutboundX86_64
import Proofs.MplexHeaderX86_64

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

def lookupIndex : Fin 3 → Fin offsets.length
  | 0 => ⟨25, by decide⟩
  | 1 => ⟨42, by decide⟩
  | 2 => ⟨56, by decide⟩

def lookupDisplacement (site : Fin 3) : Val :=
  -(1312 + BitVec.ofNat 64 offsets[(lookupIndex site).val]! + 5)

theorem lookup_decodes (site : Fin 3) :
    instructions[(lookupIndex site).val]! = ⟨.call (.rel (lookupDisplacement site)), 5⟩ := by
  revert site
  decide +kernel

theorem linked_lookup_branch {base : Val} {s : Cpu} (site : Fin 3)
    (image : ImageLoaded base s.mem) (running : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 offsets[(lookupIndex site).val]!)
    (targetCanonical : canonical (outboundBase base) = true) :
    ∃ t, Retires base [(s.rip, [(true, s.regs.rsp - 8, 8)])] s t ∧
      t.rip = outboundBase base ∧ t.regs = {s.regs with rsp := s.regs.rsp - 8} ∧
      t.mem = s.mem.writeSize .q (s.regs.rsp - 8) (s.rip + 5) ∧ t.ms = none := by
  let instruction : Instr := ⟨.call (.rel (lookupDisplacement site)), 5⟩
  have fetched := fetch_site base s (lookupIndex site).val (lookupIndex site).isLt image
    (by simpa only [getElem!_pos, (lookupIndex site).isLt] using pc)
  rw [lookup_decodes] at fetched
  have target : s.rip + 5 + lookupDisplacement site = outboundBase base := by
    rw [pc, outboundBase, BitVec.sub_eq_add_neg]
    dsimp [lookupDisplacement]
    bv_omega
  have canonicalPC : canonical (s.rip + 5 + lookupDisplacement site) = true :=
    target.symm ▸ targetCanonical
  have effect := MplexHeader.X86_64.call_effect s running (lookupDisplacement site) canonicalPC
  obtain ⟨calleePC, registers, memory, live⟩ := effect
  exact ⟨step instruction s, .body running fetched rfl rfl (.done _),
    calleePC.trans target, registers, memory, live⟩

theorem lift_lookup_trace {base : Val} {s t : Cpu} {trace : List Event}
    (run : ListOutbound.X86_64.Retires (outboundBase base) trace s t) :
    Retires base trace s t := by
  induction run with
  | done s => exact .done s
  | next retired _ ih => exact .lookup retired ih

theorem linked_lookup_return {base : Val} {s : Cpu} {count extent : Nat}
    (entry : ListOutbound.X86_64.Entry (outboundBase base) count extent s) :
    ∃ t, Retires base (ListOutbound.X86_64.callTrace (outboundBase base) s) s t ∧
      t.rip = ListOutbound.X86_64.ReturnWord s ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      t.regs.rax = 0 ∧ t.mem = ListOutbound.X86_64.resultMemory s ∧ t.ms = none := by
  obtain ⟨t, run, _, result⟩ := ListOutbound.X86_64.executes _ s entry
  exact ⟨t, lift_lookup_trace run, result⟩

end Libp2p.KeepOutbound.X86_64
