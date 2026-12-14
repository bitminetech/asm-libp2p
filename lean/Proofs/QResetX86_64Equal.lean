import Proofs.QResetX86_64Properties

namespace Libp2p.QReset.X86_64
open X86
open MplexHeader (Span subspan)
variable [placement : Placement]

set_option maxRecDepth 10000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

private theorem step_unique {base : Val} {s t u : Cpu} {e f : Event}
    (separate : MplexHeader.Disjoint base image.length (leaf base) QEvent.X86_64.image.length)
    (a : Step base s t e) (b : Step base s u f) : t = u := by
  cases a with
  | wrapper i alive pc loaded =>
    have site : Span base image.length (observed s instructions[i.val]!).1 := by
      have hd : (observed s instructions[i.val]!).1 = s.rip := by
        unfold observed QEvent.X86_64.observation
        split <;> rfl
      rw [hd, pc]
      have bound : ∀ k : Fin 17, offsets[k.val]! < 79 := by decide +kernel
      exact ⟨_, bound i, rfl⟩
    rw [show (observed s instructions[i.val]!).1 = s.rip from by unfold observed QEvent.X86_64.observation; split <;> rfl] at site
    cases b with
    | wrapper j _ _ other =>
      exact congrArg (fun instr => X86.step instr s) (Option.some.inj (loaded.symm.trans other))
    | callee loc current =>
      cases current with
      | exec k _ _ => exact False.elim (separate _ site loc)
  | callee loc step =>
    cases b with
    | wrapper j alive pc loaded =>
      have bound : ∀ k : Fin 17, offsets[k.val]! < 79 := by decide +kernel
      have site : Span base image.length s.rip := pc.symm ▸ ⟨_, bound j, rfl⟩
      cases step with
      | exec k _ _ => exact False.elim (separate _ site loc)
    | callee _ second =>
      cases step with
      | exec i running loaded =>
        cases second with
        | exec j alive fetched =>
          exact congrArg (fun instr => X86.step instr s) (Option.some.inj (loaded.symm.trans fetched))

private theorem unique {base : Val} {s t u : Cpu} {trace : List Event}
    (apart : MplexHeader.Disjoint base image.length (leaf base) QEvent.X86_64.image.length)
    (a : Retires base trace s t) (b : Retires base trace s u) : t = u := by
  induction a generalizing u with
  | done => cases b; rfl
  | next step _ ih =>
    cases b with
    | next other rest =>
      have eq := step_unique apart step other
      exact ih (eq.symm ▸ rest)

theorem trace_length {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) :
    (fullTrace base s q).length = if q.fits then 35 else 23 := by
  by_cases fits : q.fits
  · have enough := (reservation_fits q e.layout).2 fits
    simp [fullTrace, setupTrace, leafTrace, QEvent.X86_64.path, returnTrace, fits, enough]
  · have enough : ¬ (reservation q).enough := fun h => fits ((reservation_fits q e.layout).mp h)
    simp [fullTrace, setupTrace, leafTrace, QEvent.X86_64.path, returnTrace, fits, enough]

private theorem public_trace {base : Val} {s t : Cpu} {q r : Input}
    (state : s.regs.rdi = t.regs.rdi) (arg : s.regs.rsi = t.regs.rsi)
    (stackPtr : s.regs.rsp = t.regs.rsp) (header : q.header = r.header) :
    fullTrace base s q = fullTrace base t r := by
  have request : reservation q = reservation r := by simp [reservation, header]
  have branch : q.fits = r.fits := by simp [Input.fits, header]
  simp only [fullTrace, setupTrace, leafTrace, returnTrace, request, branch, header, queue, slot, stack, state, arg, stackPtr]

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s q entry
    obtain ⟨t, run, status, memory, _⟩ := execute entry
    exact ⟨t, run, status, memory⟩
  · intro base s q entry
    obtain ⟨t, run, _, _, pc, sp, live, _, _, saved⟩ := execute entry
    exact ⟨t, run, pc, sp, live, saved⟩
  · intro base s q entry
    obtain ⟨t, run, _, memory, _⟩ := execute entry
    exact ⟨t, run, fun ev h d a n p i => trace_access entry h d a n p i,
      fun a stack queue => memory ▸ frame_memory base s q a stack queue⟩
  · intro base s q entry
    obtain ⟨t, run, _, _, pc, _⟩ := execute entry
    refine ⟨t, run, pc, ?_, fun _ other => unique entry.imageSeparate other run⟩
    intro ev h same
    rcases range_trace h with first | second
    · exact entry.returnOutside.1 (same ▸ first)
    · exact entry.returnOutside.2 (same ▸ second)
  · intro base s q entry slots length safe
    obtain ⟨t, run, status, memory, _⟩ := execute entry
    refine ⟨t, run, memory, status, run.schedule slots length ?_⟩
    intro w valid
    obtain ⟨_, code, stack, queue, arg⟩ := safe w valid
    refine ⟨code, ?_⟩
    intro ev event dir ptr count h n bound hit
    have inside := trace_access entry event dir ptr count h ⟨n, bound⟩
    rcases inside with inStack | other
    · exact stack (hit ▸ inStack)
    · cases dir
      · exact other.elim (fun input => arg (hit ▸ input)) (fun state => queue (hit ▸ state))
      · apply queue
        rcases other.2 with a | a
        · exact hit ▸ subspan (by
            have v := entry.layout.2.1
            change 24 + _ ≤ _ at v
            omega) a
        · exact hit ▸ subspan other.1 a
  · intro base s t q r first second state arg sp header
    obtain ⟨sf, left, _⟩ := execute first
    obtain ⟨tf, right, _⟩ := execute second
    exact ⟨sf, tf, left, right, public_trace state arg sp header⟩
  · intro base s q entry
    obtain ⟨t, run, status, memory, _, _, _, air, _⟩ := execute entry
    exact ⟨t, run, status, memory, air⟩
  · refine ⟨?_, by decide +kernel, ?_⟩
    · change (setup.map Prod.snd ++ [(⟨.call (.rel callDelta), 5⟩ : Instr)] ++ finish.map Prod.snd).all timingSafe = true
      rfl
    · intro base s q entry
      obtain ⟨t, run, _⟩ := execute entry
      exact ⟨t, run, trace_length entry⟩
  · intro base s q entry
    obtain ⟨t, run, _, _, _, _, live, air, bits, _⟩ := execute entry
    exact ⟨t, run, live, bits, air⟩

#print axioms equal

end Libp2p.QReset.X86_64
