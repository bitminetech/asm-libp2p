import Requirements.KeepOutboundARM64Equal

namespace Libp2p.KeepOutbound.ARM64
open Arm64
open Reference.KeepOutbound
open ListOutbound.ARM64 (Span)
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable {base : Address} {s t u : State} {tr tr' : List Access} {inst : Instr}

theorem safeWords : instructions.all timingSafe = true := by decide +kernel
theorem safeLeaf : ListOutbound.ARM64.instructions.all timingSafe = true := by decide +kernel

theorem Located.safe {pc : Address} (h : Located base pc inst) : timingSafe inst = true := by
  rcases h with ⟨i,_,rfl⟩ | ⟨_,_,j,rfl⟩
  · have lt : i.val < instructions.length := i.isLt
    rw [getElem!_pos instructions i.val lt]
    exact List.all_eq_true.mp safeWords _ (List.getElem_mem _)
  · have lt : j.val < ListOutbound.ARM64.instructions.length := j.isLt
    rw [getElem!_pos ListOutbound.ARM64.instructions j.val lt]
    exact List.all_eq_true.mp safeLeaf _ (List.getElem_mem _)

theorem observedPC (s : State) (inst : Instr) : (observe s inst).1 = s.pc := by
  cases inst <;> rfl

theorem Located.code {pc : Address} (h : Located base pc inst) : CodeByte base pc := by
  rcases h with ⟨i,rfl,_⟩ | ⟨i,rfl,_⟩
  · exact .inl ⟨4*i.val,by have := i.isLt;omega,rfl⟩
  · have hi : i.val < ListOutbound.ARM64.words.length := i.isLt
    exact .inr ⟨4*i.val,by omega,rfl⟩

theorem Retires.sites (run : Retires base tr s t) : ∀ ev ∈ tr, CodeByte base ev.1 := by
  induction run with
  | done => simp
  | step _ _ site _ _ ih =>
    intro ev h
    rcases List.mem_cons.mp h with rfl|h
    · rw [observedPC];exact site.code
    · exact ih _ h

theorem Retires.unique (r : Retires base tr s t) (r' : Retires base tr' s u)
    (pc : t.pc = u.pc) (outside : ¬CodeByte base t.pc) : t = u ∧ tr = tr' := by
  induction r generalizing tr' u with
  | done =>
    cases r' with
    | done => exact ⟨rfl,rfl⟩
    | step _ _ site _ _ => exact (outside site.code).elim
  | step _ fetched site _ _ ih =>
    cases r' with
    | done => exact (outside (pc.symm ▸ site.code)).elim
    | step _ fetched' _ _ tail =>
      obtain rfl := Option.some.inj (fetched.symm.trans fetched')
      obtain ⟨rfl,rfl⟩ := ih tail pc outside
      exact ⟨rfl,rfl⟩

end Libp2p.KeepOutbound.ARM64
