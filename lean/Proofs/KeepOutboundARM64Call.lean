import Proofs.KeepOutboundARM64Frame
import Proofs.ListOutboundARM64

namespace Libp2p.KeepOutbound.ARM64

open Arm64


theorem Retires.append {base : Address} {s t u : State} {first last : List Access}
    (before : Retires base first s t) (after : Retires base last t u) :
    Retires base (first ++ last) s u := by
  induction before with
  | done => exact after
  | step running fetched site allowed _ ih =>
    exact .step running fetched site allowed (ih after)

theorem Run.retire {base : Address} {tr : List Access} {s t : State}
    (run : Run base tr s t) : Retires base tr s t := by
  induction run with
  | done s => exact .done s
  | next step _ ih => exact Retires.append step ih

def lookupSite : Fin 3 → Fin words.length
  | 0 => ⟨22, by decide⟩
  | 1 => ⟨38, by decide⟩
  | 2 => ⟨48, by decide⟩

theorem lookup_decodes (site : Fin 3) :
    instructions[(lookupSite site).val] =
      .bl (-(1232 + BitVec.ofNat 64 (4 * (lookupSite site).val))) := by
  revert site
  decide +kernel

private def isPair : Instr → Bool
  | .ldp .. | .stp .. => true
  | _ => false

private theorem lookup_not_pair (site : ListOutbound.ARM64.Site) :
    isPair ListOutbound.ARM64.instructions[site.val]! = false := by
  revert site
  decide +kernel

theorem linked_lookup_branch {base : Address} {s : State} (site : Fin 3)
    (image : HasImage base s.mem) (pc : s.pc = atSite base (lookupSite site).val)
    (running : s.status = .Running) :
    Retires base [(s.pc, none)] s
      ((s.writeReg64 .lr (s.pc + 4)).setPC (outboundBase base)) := by
  let displacement : Address := -(1232 + BitVec.ofNat 64 (4 * (lookupSite site).val))
  have fetched : (program base).fetchMem s.mem s.pc = some (.bl displacement) := by
    rw [pc]
    exact (fetch_instruction image (lookupSite site)).trans (congrArg some (lookup_decodes site))
  have target : s.pc + displacement = outboundBase base := by
    rw [pc, atSite, outboundBase, BitVec.sub_eq_add_neg]
    dsimp [displacement]
    bv_omega
  have effect : (program base).evalInst (.bl displacement) s =
      (s.writeReg64 .lr (s.pc + 4)).setPC (outboundBase base) := by
    change (s.writeReg64 .lr (s.pc + 4)).setPC (s.pc + displacement) = _
    rw [target]
  rw [← effect]
  exact .step running fetched (.inl ⟨lookupSite site,pc,
    (getElem!_pos instructions _ (show (lookupSite site).val < instructions.length from
      (lookupSite site).isLt)).trans (lookup_decodes site)⟩) trivial (.done _)


theorem lift_lookup_trace {base : Address} {s t : State} {trace : List Access}
    (run : ListOutbound.ARM64.FetchedTrace (outboundBase base) trace s t)
    (sites : ∀ event ∈ trace, ∃ i, event.1 = ListOutbound.ARM64.atSite (outboundBase base) i) :
    Retires base trace s t := by
  induction run with
  | done s => exact .done s
  | @step site s t u trace loaded running allowed effect rest ih =>
    have fetched : (program base).fetchMem s.mem s.pc =
        some ListOutbound.ARM64.instructions[site.val]! := loaded
    have eval : (program base).evalInst ListOutbound.ARM64.instructions[site.val]! s = t := effect
    have notPair := lookup_not_pair site
    have agrees (inst : Instr) (h : isPair inst = false) :
        observe s inst = ListOutbound.ARM64.observe s inst ∧
        granted s inst = ListOutbound.ARM64.granted s inst := by
      cases inst <;> simp_all [isPair, observe, granted]
    obtain ⟨observes, grants⟩ := agrees _ notPair
    have allows : granted s ListOutbound.ARM64.instructions[site.val]! :=
      grants ▸ allowed
    rw [← observes]
    obtain ⟨idx,addr⟩ := sites _ List.mem_cons_self
    have here : s.pc = ListOutbound.ARM64.atSite (outboundBase base) idx := addr
    exact .step running fetched (.inr ⟨idx,here,site,rfl⟩) allows
      (eval ▸ ih (fun _ h => sites _ (List.mem_cons_of_mem _ h)))

theorem linked_lookup_return {base : Address} {count extent : Nat} {s : State}
    (entry : ListOutbound.ARM64.Entry (outboundBase base) count extent s) :
    Retires base (ListOutbound.ARM64.callTrace (outboundBase base) s) s (ListOutbound.ARM64.afterReturn s) ∧
    (ListOutbound.ARM64.afterReturn s).mem = ListOutbound.ARM64.resultMemory s ∧
    (ListOutbound.ARM64.afterReturn s).sp = s.sp ∧ (ListOutbound.ARM64.afterReturn s).pstate = s.pstate ∧
    (ListOutbound.ARM64.afterReturn s).readReg64 .x0 = 0 := by
  obtain ⟨_, trace, result⟩ := ListOutbound.ARM64.first_return entry
  refine ⟨lift_lookup_trace trace ?_,result⟩
  intro event member
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
  exact ⟨i,rfl⟩

end Libp2p.KeepOutbound.ARM64
