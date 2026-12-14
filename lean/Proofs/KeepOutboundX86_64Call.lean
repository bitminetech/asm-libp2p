import Requirements.KeepOutboundX86_64
import Proofs.ListOutboundX86_64
import Proofs.MplexHeaderX86_64

namespace Libp2p.KeepOutbound.X86_64

open X86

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
      t.mem = s.mem.writeSize .q (s.regs.rsp - 8) (s.rip + 5) ∧ t.ms = none ∧
      VarintLength.X86_64.ambient t = VarintLength.X86_64.ambient s ∧
      t.flags.df = s.flags.df ∧ t.oracle.bits = s.oracle.bits := by
  let instruction : Instr := ⟨.call (.rel (lookupDisplacement site)), 5⟩
  have fetched := fetch_site base s (lookupIndex site).val (lookupIndex site).isLt image
    (by simpa only [getElem!_pos, (lookupIndex site).isLt] using pc)
  rw [lookup_decodes] at fetched
  have target : s.rip + 5 + lookupDisplacement site = outboundBase base := by
    rw [pc, outboundBase, BitVec.sub_eq_add_neg]
    dsimp [lookupDisplacement]
    bv_omega
  have canonicalPC : canonical (s.rip + 5#64 + lookupDisplacement site) = true :=
    target.symm ▸ targetCanonical
  have effect := MplexHeader.X86_64.call_effect s running (lookupDisplacement site) canonicalPC
  obtain ⟨calleePC, registers, memory, live⟩ := effect
  refine ⟨step instruction s, .body (lookupIndex site) pc (lookup_decodes site) running fetched rfl rfl (.done _),
    calleePC.trans target, registers, memory, live, ?_, ?_, ?_⟩
  all_goals simp [instruction,step,Cpu.stopped,running,Op.lockIllegal,Cpu.push,
    canonicalPC,Cpu.setRip,Cpu.setReg,Cpu.writeMem,VarintLength.X86_64.ambient]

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
      t.regs.rax = 0 ∧ t.mem = ListOutbound.X86_64.resultMemory s ∧ t.ms = none ∧ ListOutbound.X86_64.Kept s t := by
  obtain ⟨t, run, _, result⟩ := ListOutbound.X86_64.executes _ s entry
  obtain ⟨pc,sp,val,mem,live⟩ := result
  exact ⟨t,lift_lookup_trace run,pc,sp,val,mem,live,ListOutbound.X86_64.kept_of_retires run⟩

end Libp2p.KeepOutbound.X86_64
