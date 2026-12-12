import Proofs.OnAppScoreX86_64Schedule

namespace Libp2p.OnAppScore.X86_64

open X86
open MplexHeader (Disjoint Span subspan)
open MplexHeader.X86_64.Memory (Agree)
open VarintLength.X86_64 (ambient)

variable [placement : Placement] [peerPlacement : Peer.X86_64.Placement]

set_option linter.unusedSimpArgs false
set_option maxRecDepth 14000
set_option maxHeartbeats 2800000

omit placement peerPlacement in
private theorem observation_pc (s : Cpu) (i : Instr) : (Peer.X86_64.observation s i).1 = s.rip := by
  cases i with
  | mk op len =>
    cases op <;> try rfl
    · rename_i k size dst src
      cases k <;> cases size <;> rfl
    · rename_i target
      cases target <;> rfl

omit peerPlacement in
theorem wrapper_pc {base s} (i : Fin 15) (pc : s.rip = site base i) :
    Span base image.length (Peer.X86_64.observation s instructions[i.val]!).1 := by
  have small : ∀ i : Fin 15, offsets[i.val]! < 59 := by decide +kernel
  exact ⟨offsets[i.val]!,small i,(observation_pc _ _).trans pc⟩

theorem Step.location {base s t event} (edge : Step base s t event) :
    Span base image.length event.1 ∨ Span (leaf base) Peer.X86_64.image.length event.1 ∨
      Span (Peer.X86_64.leaf (leaf base)) Slot.X86_64.image.length event.1 := by
  cases edge with
  | wrapper i _ pc _ => exact .inl (wrapper_pc i pc)
  | peer edge => exact .inr edge.location

theorem Retires.location {base s t events event} (run : Retires base events s t)
    (member : event ∈ events) :
    Span base image.length event.1 ∨ Span (leaf base) Peer.X86_64.image.length event.1 ∨
      Span (Peer.X86_64.leaf (leaf base)) Slot.X86_64.image.length event.1 := by
  induction run with
  | done => simp at member
  | @next before middle _ event _ edge _ ih =>
    rcases List.mem_cons.mp member with eq | other
    · exact eq ▸ edge.location
    · exact ih other

noncomputable def Step.provenance {base s t event} (_edge : Step base s t event) :
    Prop := (∃ i : Fin 15, fetch base s = some instructions[i.val]! ∧
      t = step instructions[i.val]! s ∧ Span base image.length event.1) ∨
      Peer.X86_64.Step (leaf base) s t event

theorem Step.proven {base s t event} (edge : Step base s t event) : edge.provenance := by
  cases edge with
  | wrapper i _ pc loaded => exact .inl ⟨i,loaded,rfl,wrapper_pc i pc⟩
  | peer step => exact .inr step

theorem Step.unique {base original extent g s t u event} (e : Entry base original extent g)
    (one : Step base s t event) (two : Step base s u event) : t = u := by
  rcases one.proven with ⟨i,x,ti,here⟩ | child
  · rcases two.proven with ⟨j,y,uj,_⟩ | other
    · rw [ti,uj,Option.some.inj (x.symm.trans y)]
    · exact (other.location.elim (e.codePeer _ here) (e.codeSlot _ here)).elim
  · rcases two.proven with ⟨_,_,_,here⟩ | other
    · exact (child.location.elim (e.codePeer _ here) (e.codeSlot _ here)).elim
    · exact child.unique e.peerSlot other

theorem Retires.unique {base original extent g s t u events} (e : Entry base original extent g)
    (one : Retires base events s t) (two : Retires base events s u) : t = u := by
  induction one generalizing u with
  | done => cases two; rfl
  | next first _ ih =>
    cases two with
    | next second tail =>
      cases first.unique e second
      exact ih tail

omit placement peerPlacement in
private def Kept (s t : Cpu) : Prop :=
  t.oracle.bits = s.oracle.bits ∧ ambient t = ambient s ∧
    ∀ r, Preserved r → t.regs.get r = s.regs.get r

omit placement peerPlacement in
private theorem kept_trans {s t u : Cpu} (st : Kept s t) (tu : Kept t u) : Kept s u :=
  ⟨tu.1.trans st.1, tu.2.1.trans st.2.1, fun r h => (tu.2.2 r h).trans (st.2.2 r h)⟩

omit peerPlacement in
private theorem kept_instruction (s : Cpu) (live : s.ms = none) (i : Fin 15) :
    Kept s (step instructions[i.val]! s) := by
  obtain ⟨j, bound⟩ := i
  have sites' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
      j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
  rcases sites' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try
    (change Kept s (step ⟨.jcc .e 18, 2⟩ s)
     rw [Peer.X86_64.branch_absent s live]
     split
     · unfold Cpu.setRipChecked
       split
       · exact ⟨rfl, rfl, fun _ _ => rfl⟩
       · simp only [Cpu.halt, live]
         exact ⟨rfl, rfl, fun _ _ => rfl⟩
     · exact ⟨rfl, rfl, fun _ _ => rfl⟩)
  all_goals
    simp only [Kept, instructions, sites, setup, finish, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.getElem!_cons_succ, List.getElem!_cons_zero, ambient]
    simp only [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable, live, Bool.false_or, Bool.or_false, Bool.not_false,
      Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, wellFormed2, Operand.isMem, Cpu.push, Cpu.halt,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.readMem, Cpu.setReg, Cpu.setRip,
      Cpu.setFlags, Cpu.undefBit, Ea.addr, Ea.offset]
  all_goals try
    (by_cases h : canonical (s.rip + 5#64 + callDelta) = true <;> simp only [h, if_true, if_false])
  all_goals try
    (by_cases h : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true <;> simp only [h, if_true, if_false])
  all_goals
    try refine ⟨rfl, rfl, ?_⟩
    intro r h
    cases r <;> simp_all [Preserved, Regs.get, Regs.set]

private theorem Retires.wrapper_kept {base original extent g s t events}
    (entry : Entry base original extent g) (run : Retires base events s t)
    (outer : ∀ event ∈ events, Span base image.length event.1) : Kept s t := by
  induction run with
  | done => exact ⟨rfl,rfl,fun _ _ => rfl⟩
  | @next before middle _ event _ edge _ ih =>
    have stepKept : Kept before middle := by
      cases edge with
      | wrapper i live _ _ => exact kept_instruction _ live i
      | peer step =>
        have wrapper := outer _ List.mem_cons_self
        exact (step.location.elim (entry.codePeer _ wrapper) (entry.codeSlot _ wrapper)).elim
    exact kept_trans stepKept (ih (fun _ h => outer _ (List.mem_cons_of_mem _ h)))

omit placement peerPlacement in
private theorem sites_small (i : Fin 15) : offsets[i.val]! < 59 := by
  have all : ∀ j : Fin 15, offsets[j.val]! < 59 := by decide +kernel
  exact all i

omit peerPlacement in
private theorem at_wrapper (base : Val) (i : Fin 15) (data : List (Bool × Val × Nat)) :
    Span base image.length (site base i, data).1 :=
  ⟨offsets[i.val]!, sites_small i, rfl⟩

omit peerPlacement in
private theorem setup_here (base : Val) (s : Cpu) {event : Event} (h : event ∈ setupTrace base s) :
    Span base image.length event.1 := by
  simp only [setupTrace, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> exact at_wrapper _ _ _

omit peerPlacement in
private theorem select_here (base : Val) (s : Cpu) (g : Peer.Geometry) {event : Event}
    (h : event ∈ ([(site base 5, [(false, output s, 8)]), (site base 6, []), (site base 7, [])] ++
      (if result s g = 0 then [] else hitTrace base s g))) : Span base image.length event.1 := by
  rw [List.mem_append] at h
  rcases h with initial | hit
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at initial
    rcases initial with rfl | rfl | rfl <;> exact at_wrapper _ _ _
  · split at hit
    · simp at hit
    · simp only [hitTrace, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl | rfl <;> exact at_wrapper _ _ _

theorem effects {base s extent g} (entry : Entry base s extent g) :
    Kept s (finalState base s g) := by
  let child := Peer.X86_64.finalState (ready base s) g
  have childEntry := compose_peer entry
  obtain ⟨_,childPC,childSP',live,_,mem⟩ := Peer.X86_64.serial childEntry
  have addr : child.rip = site base 5 := childPC.trans (readSize_writeSize_q _ _ _)
  have sp : child.regs.rsp = frame s := by
    change _ = _
    rw [childSP']
    change childSP s + 8#64 = _
    rw [child_from_frame]
    apply BitVec.sub_add_cancel
  obtain ⟨select,pathPC,pathSP,pathMem,pathLive⟩ := selected_steps entry addr sp live mem
  obtain ⟨tail,_⟩ := epilogue entry pathPC pathSP pathMem pathLive
  have head := (checked_setup entry).1.wrapper_kept entry (fun _ h => setup_here base s h)
  have inherited := Peer.X86_64.callable_kept childEntry
  have keptChild : Kept (ready base s) child := ⟨inherited.1,inherited.2.1,fun r keeps =>
    inherited.2.2 r (by cases r <;> simp_all [Preserved,Peer.X86_64.Preserved])⟩
  have keptSelect := select.wrapper_kept entry (fun _ h => select_here base s g h)
  have keptTail := tail.wrapper_kept entry (fun event h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> exact at_wrapper _ _ _)
  exact kept_trans head (kept_trans keptChild (kept_trans keptSelect keptTail))

end Libp2p.OnAppScore.X86_64
