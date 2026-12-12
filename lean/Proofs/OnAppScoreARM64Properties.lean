import Proofs.OnAppScoreARM64Concurrency
import Requirements.OnAppScoreARM64Equal
import Proofs.PeerARM64Equal

namespace Libp2p.OnAppScore.ARM64

open Arm64
open MplexHeader (Span Disjoint)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (ambient)

variable [placement : Placement] [peerPlacement : Peer.ARM64.Placement]

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

theorem effectsExact {base s extent g} (e : Entry base s extent g) :
    (finalState base s g).trace = s.trace ∧ ambient (finalState base s g) = ambient s := by
  let middle := Peer.ARM64.finalState (leaf base) (ready base s) g
  have inherited := Peer.ARM64.effectsExact (compose_peer e)
  have wrapper (t : State) :
      let final := finish s (afterUpdate base s g (afterLookup base s g t))
      final.trace = t.trace ∧ ambient final = (ambient t).writeReg64 .sp s.sp := by
    dsimp only
    unfold afterUpdate
    split <;> exact ⟨rfl, rfl⟩
  exact ⟨(wrapper middle).1.trans inherited.1,
    (wrapper middle).2.trans (congrArg (fun t : State => t.writeReg64 .sp s.sp) inherited.2)⟩

theorem preserved {base s extent g} (e : Entry base s extent g) :
    ∀ r : BitVec 5, 19 ≤ r.toNat →
      (finalState base s g).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  intro r kept
  by_cases fp : r = 29#5
  · subst r
    rfl
  by_cases lr : r = 30#5
  · subst r
    rfl
  have zero : r ≠ 0#5 := by intro h; subst r; exact (by decide : ¬19 ≤ (0#5).toNat) kept
  have two : r ≠ 2#5 := by intro h; subst r; exact (by decide : ¬19 ≤ (2#5).toNat) kept
  have three : r ≠ 3#5 := by intro h; subst r; exact (by decide : ¬19 ≤ (3#5).toNat) kept
  have four : r ≠ 4#5 := by intro h; subst r; exact (by decide : ¬19 ≤ (4#5).toNat) kept
  have five : r ≠ 5#5 := by intro h; subst r; exact (by decide : ¬19 ≤ (5#5).toNat) kept
  have six : r ≠ 6#5 := by intro h; subst r; exact (by decide : ¬19 ≤ (6#5).toNat) kept
  have start : (ready base s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    simp [ready, Slot.ARM64.x2, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      two, fp, lr]
  have wrapper (t : State) :
      (finish s (afterUpdate base s g (afterLookup base s g t))).readReg64 (.gpr r) =
        t.readReg64 (.gpr r) := by
    unfold afterUpdate
    split <;> simp [finish, afterLookup, Slot.ARM64.x3, Slot.ARM64.x4, Slot.ARM64.x5,
      x6, State.readReg64, State.writeReg64, State.setPC, RegFile.read,
      RegFile.write, zero, three, four, five, six, fp, lr]
  exact (wrapper _).trans ((Peer.ARM64.abiExact (compose_peer e) r (by omega)).trans start)

omit placement peerPlacement in
theorem wrapper_access (s : State) (g : Peer.Geometry) (extent : Nat) (base : Val)
    {event : Access} (member : event ∈ setupTrace base s ∨ event ∈ tailTrace base s g)
    {p n w} (seen : (p,n,w) ∈ event.2) : Authorized s g extent p n w := by
  have frameWord (i : Nat) (bound : 10 + i < 16) (write : Bool) :
      Authorized s g extent (frame s + BitVec.ofNat 64 (8 * i)) 8 write := by
    refine .inl ⟨rfl, ⟨⟨10+i,bound⟩, ?_⟩⟩
    rw [frame_pos]
    congr 1
    apply congrArg (BitVec.ofNat 64)

    change 80 + 8*i = 8*(10+i)
    omega
  obtain start | tail := member
  · simp only [setupTrace, List.mem_cons, List.not_mem_nil, or_false] at start
    rcases start with rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at seen <;>
      rcases seen with seen | seen <;> cases seen
    · simpa using frameWord 0 (by decide) true
    · exact frameWord 1 (by decide) true
    · exact frameWord 2 (by decide) true
    · exact frameWord 3 (by decide) true
  · have root : event ∈ [(site base 5, [(resultSlot s, 8, false)]), (site base 6, [])] ∨
        event ∈ (if result s g = 0 then [] else
          [(site base 7, [(frame s + 16, 8, false), (frame s + 24, 8, false)]),
           (site base 8, [(input s + 8, 8, false)]), (site base 9, []),
           (site base 10, [(scoreAddress s g, 8, true)])]) ∨
        event ∈ [(site base 11, []), (site base 12, [(frame s, 8, false), (frame s + 8, 8, false)]),
          (site base 13, [])] := by simpa only [tailTrace, List.mem_append, or_assoc] using tail
    rcases root with initial | changed | suffix
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at initial
      rcases initial with rfl | rfl <;> simp only [List.mem_singleton, List.not_mem_nil] at seen
      cases seen
      exact frameWord 4 (by decide) false
    · split at changed
      · simp at changed
      next hit =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at changed
        rcases changed with rfl | rfl | rfl | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
          rcases seen with seen | seen <;> cases seen
          · exact frameWord 2 (by decide) false
          · exact frameWord 3 (by decide) false
        · simp only [List.mem_singleton] at seen
          cases seen
          exact .inr (.inl ⟨rfl, .inr (.inl rfl)⟩)
        · simp at seen
        · simp only [List.mem_singleton] at seen
          cases seen
          exact .inr (.inl ⟨rfl, hit, rfl⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at suffix
      rcases suffix with rfl | rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
      rcases seen with seen | seen <;> cases seen
      · simpa using frameWord 0 (by decide) false
      · exact frameWord 1 (by decide) false

theorem footprint {base s extent g} (e : Entry base s extent g)
    {event : Access} (member : event ∈ fullTrace base s g)
    {p n w} (seen : (p,n,w) ∈ event.2) : Authorized s g extent p n w := by
  simp only [fullTrace, List.mem_append, or_assoc] at member
  rcases member with start | peer | tail
  · exact wrapper_access s g extent base (.inl start) seen
  · have access := Peer.ARM64.footprint (compose_peer e) peer seen
    obtain ⟨nodeEq, inputEq, outputEq, _⟩ := ready_regs base s
    rcases access with ⟨rfl,i,h⟩ | ⟨rfl,data⟩ | ⟨rfl,read,i,bound,align,h⟩
    · exact .inl ⟨rfl, ⟨⟨i.val, by have := i.isLt; omega⟩,
        h.trans (congrArg (fun a => a + BitVec.ofNat 64 (8*i.val)) (child_stack base s))⟩⟩
    · cases w
      · rcases data with source | ⟨i,bound,align,h⟩
        · exact .inr (.inl ⟨rfl,.inl (source.trans inputEq)⟩)
        · exact .inr (.inl ⟨rfl,.inr (.inr ⟨i,bound,align,by rwa [nodeEq] at h⟩)⟩)
      · exact .inl ⟨rfl, ⟨14, (data.trans outputEq).trans (frame_pos s 32)⟩⟩
    · exact .inr (.inr ⟨rfl,read,i,bound,align,by rwa [nodeEq] at h⟩)
  · exact wrapper_access s g extent base (.inr tail) seen

theorem outside {base s extent g} (e : Entry base s extent g) (a : Val)
    (outside : ¬ Span (stack s) 128 a)
    (allowed : result s g = 0 ∨ ¬ Span (scoreAddress s g) 8 a) :
    (finalState base s g).mem.cells a = s.mem.cells a := by
  have free : Disjoint a 1 (stack s) 128 := by
    rintro p ⟨i,hi,rfl⟩ inside
    have zero : i = 0 := by omega
    subst i
    exact outside (by simpa using inside)
  have prior := peer_agree base s g free a ⟨0,by decide,(BitVec.add_zero _).symm⟩
  rw [final_memory e]
  unfold updated
  split
  · exact prior
  next hit =>
    have safe := allowed.resolve_left hit
    exact (MplexHeader.ARM64.Memory.write64_outside _ _ _ _ safe).trans prior

theorem permissions {base s extent g} (e : Entry base s extent g) (a : Val) :
    (finalState base s g).mem.perm a = s.mem.perm a := by
  rw [final_memory e]
  unfold updated
  split
  · exact peer_perm base s g a
  · simp only [Memory.write64, VarintLength.ARM64.write8_perm]
    exact peer_perm base s g a

omit placement peerPlacement in
private theorem wrapper_pc {base s t event} (i : Fin 14)
    (pc : s.pc = site base i) (eventEq : event = Peer.ARM64.observed s t) : Span base 56 event.1 := by
  subst event
  exact ⟨4 * i.val, by have := i.isLt; omega, pc⟩

private theorem peer_pc {base s t event} (step : Peer.ARM64.Step (leaf base) s t event) :
    Span (leaf base) 96 event.1 ∨ Span (Peer.ARM64.leaf (leaf base)) 76 event.1 :=
  Peer.ARM64.retire_pc (.next step (.done _)) List.mem_cons_self

theorem same_step {base original extent g s t u event otherEvent} (e : Entry base original extent g)
    (first : Step base s t event) (second : Step base s u otherEvent)
    (pcEq : event.1 = otherEvent.1) : t = u := by
  cases first with
  | wrapper i _ pc fetched _ =>
    cases second with
    | wrapper j _ _ other _ =>
      rw [fetched] at other
      rw [Option.some.inj other]
    | peer other =>
      have inside := pcEq ▸ wrapper_pc i pc rfl
      exact ((peer_pc other).elim (e.imagePeer _ inside) (e.imageSlot _ inside)).elim
  | peer step =>
    cases second with
    | wrapper i _ pc _ _ =>
      have inside := pcEq.symm ▸ wrapper_pc i pc rfl
      exact ((peer_pc step).elim (e.imagePeer _ inside) (e.imageSlot _ inside)).elim
    | peer other => exact Peer.ARM64.same_step e.peerSlot step other pcEq

theorem deterministic {base original extent g s t u trace} (e : Entry base original extent g)
    (first : Retires base trace s t) (second : Retires base trace s u) : t = u := by
  induction first generalizing u with
  | done => cases second; rfl
  | next step _ ih =>
    cases second with
    | next other rest =>
      have same := same_step e step other rfl
      cases same
      exact ih rest

theorem retire_pc {base s t trace event} (run : Retires base trace s t)
    (member : event ∈ trace) :
    Span base 56 event.1 ∨ Span (leaf base) 96 event.1 ∨
      Span (Peer.ARM64.leaf (leaf base)) 76 event.1 := by
  induction run with
  | done => simp at member
  | next step _ ih =>
    rcases List.mem_cons.mp member with eq | tail
    · subst event
      cases step with
      | wrapper i _ pc _ _ => exact .inl (wrapper_pc i pc rfl)
      | peer step => exact .inr (peer_pc step)
    · exact ih tail

omit peerPlacement in
private theorem prepared_handle {base s extent g} [Peer.ARM64.Placement]
    (e : Entry base s extent g) : Peer.ARM64.handle (ready base s) = handle s := by
  unfold Peer.ARM64.handle
  rw [(ready_regs base s).2.1]
  have memory : Agree (before s) s.mem (input s) 16 :=
    before_agree s (fun a h stack => e.inputStack a h (frame_member s stack))
  have readable : Agree (before s) s.mem (input s) 8 := by
    intro a h
    obtain ⟨i,within,rfl⟩ := h
    exact memory _ ⟨i,by omega,rfl⟩
  change (before s).read64 (input s) = s.mem.read64 (input s)
  exact readable.read64

omit peerPlacement in
private theorem prepared_header {base s extent g} [Peer.ARM64.Placement]
    (e : Entry base s extent g) (range : Slot.Handle.index (handle s) < g.count) :
    Peer.ARM64.headerAt (ready base s) (Slot.offsetWord (Peer.slotTable g) (handle s)) =
      header s (g.start + Slot.Handle.index (handle s) * Peer.stride) := by
  have word : Slot.low32 (handle s) = BitVec.ofNat 64 (Slot.Handle.index (handle s)) := by
    rw [← Slot.low32_nat]
    exact (BitVec.ofNat_toNat 64 _).symm
  have offset := (Slot.recordOffset_word (Peer.slotTable g) (Peer.valid_slot e.valid) range).1
  unfold Peer.ARM64.headerAt Slot.offsetWord
  rw [(ready_regs base s).1, word, offset]
  have memory : Agree (before s) s.mem (node s) extent :=
    before_agree s (fun a h stack => e.stateStack a h (frame_member s stack))
  have bound := (Slot.record_range (Peer.slotTable g) (Peer.valid_slot e.valid) range).2.2.1
  exact (memory.subspan bound).read64

theorem public_trace {base s t extent g} (es : Entry base s extent g) (et : Entry base t extent g)
    (state : node s = node t) (arg : input s = input t) (sp : s.sp = t.sp)
    (word : handle s = handle t)
    (record : Slot.Handle.index (handle s) < g.count →
      header s (g.start + Slot.Handle.index (handle s) * Peer.stride) =
      header t (g.start + Slot.Handle.index (handle t) * Peer.stride)) :
    fullTrace base s g = fullTrace base t g := by
  have frames : frame s = frame t := congrArg (fun p => p - 48#64) sp
  have out : resultSlot s = resultSlot t := congrArg (fun p => p + 32#64) frames
  have lookups : result s g = result t g := by
    unfold result
    apply congrArg (BitVec.ofNat 64)
    unfold Peer.lookup
    dsimp only
    by_cases h : Slot.Handle.index (handle s) < g.count
    · have headerEqual := record h
      rw [← word] at headerEqual
      simp only [← word, if_pos h, headerEqual]
    · simp only [← word, if_neg h]
  have child : Peer.ARM64.fullTrace (leaf base) (ready base s) g =
      Peer.ARM64.fullTrace (leaf base) (ready base t) g := by
    obtain ⟨ns,is,os,_⟩ := ready_regs base s
    obtain ⟨nt,it,ot,_⟩ := ready_regs base t
    apply Peer.ARM64.public_trace _ _ _ _ es.valid (ns.trans (state.trans nt.symm))
      (is.trans (arg.trans it.symm)) (os.trans (out.trans ot.symm)) frames
      ((prepared_handle es).trans (word.trans (prepared_handle et).symm))
    rw [prepared_handle es, prepared_handle et]
    intro inside
    have bounded : Slot.Handle.index (handle s) < g.count := by
      rw [BitVec.lt_def, Slot.low32_nat, Slot.countWord, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Slot.count_lt_word (Peer.valid_slot es.valid))] at inside
      exact inside
    have boundedT : Slot.Handle.index (handle t) < g.count := word ▸ bounded
    rw [prepared_header es bounded, prepared_header et boundedT]
    exact record bounded
  simp only [fullTrace, setupTrace, tailTrace, scoreAddress, frames, out, state, arg, lookups, child]

end Libp2p.OnAppScore.ARM64
