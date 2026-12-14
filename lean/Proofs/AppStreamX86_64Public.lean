import Proofs.AppStreamX86_64Memory
import Proofs.AppStreamPublic
import Requirements.AppStreamX86_64Equal

namespace Libp2p.AppStream.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)

variable [placement : Placement] [inner : Stream.X86_64.Placement]

set_option maxRecDepth 12000
set_option maxHeartbeats 900000

omit inner in
theorem appLocation {base : Val} {s : Cpu} {i : Fin 19} (pc : s.rip = site base i) :
    Span base image.length (observation s instructions[i.val]!).1 := by
  have bound : ∀ k : Fin 19, offsets[k.val]! < 75 := by decide +kernel
  have observed (ins : Instr) : (observation s ins).1 = s.rip := by
    cases ins with
    | mk op n =>
      cases op <;> try rfl
      case bin kind _ _ _ => cases kind <;> rfl
      case call target => cases target <;> rfl
  exact ⟨offsets[i.val]!, bound i, (observed _).trans pc⟩

theorem Step.parts {base : Val} {s t : Cpu} {event : Access} (r : Step base s t event) :
    (Span base image.length event.1 ∧ ∃ ins, fetch base s = some ins ∧ t = step ins s) ∨
    Stream.X86_64.Step (leaf base) s t event := by
  cases r with
  | app i _ pc fetched => exact .inl ⟨appLocation pc, _, fetched, rfl⟩
  | stream st => exact .inr st

theorem exclusive {base : Val} {s t u : Cpu} {extent : Nat} {g : Geometry} {event : Access}
    (e : Entry base s extent g) (hit : Span base image.length event.1)
    (callee : Stream.X86_64.Step (leaf base) t u event) : False := by
  rcases callee.location with h | h
  · exact e.appStreamApart _ hit h
  · exact e.appSlotApart _ hit h

theorem unique {base : Val} {s t u v : Cpu} {extent : Nat} {g : Geometry} {events : List Access}
    (e : Entry base s extent g) (a : Retires base events t u) (b : Retires base events t v) : u = v := by
  induction a generalizing v with
  | done => cases b; rfl
  | @next t k obs tail u edge rest ih =>
    cases b with
    | @next _ j _ _ _ other after =>
      have same : k = j := by
        rcases edge.parts with ⟨h, i, f, r⟩ | st <;> rcases other.parts with ⟨q, l, f', r'⟩ | st'
        · rw [r, r', Option.some.inj (f.symm.trans f')]
        · exact (exclusive e h st').elim
        · exact (exclusive e q st).elim
        · exact st.unique e.streamSlotApart st'
      subst j
      exact ih after

theorem noEarly {base : Val} {s t u : Cpu} {extent : Nat} {g : Geometry} {events : List Access}
    (e : Entry base s extent g) (run : Retires base events t u) (event : Access)
    (member : event ∈ events) : event.1 ≠ s.mem.readSize .q s.regs.rsp := by
  induction run with
  | done => exact (List.not_mem_nil member).elim
  | next edge _ ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · intro same
      rcases edge.parts with ⟨hit, _⟩ | called
      · exact e.returnOutside.1 (same ▸ hit)
      rcases called.location with h | h
      · exact e.returnOutside.2.1 (same ▸ h)
      · exact e.returnOutside.2.2 (same ▸ h)
    · exact ih tail

open Stream.X86_64 (traceState)

theorem beforeHeader {base : Val} {s : Cpu} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) {off : Nat} (fits : off + 8 ≤ extent) :
    Slot.X86_64.headerAt (traceState (staged base s 5)) (BitVec.ofNat 64 off) = wordAt s off := by
  apply readAgree (m := (staged base s 5).mem) (n := s.mem)
  exact fun a h => stagedMemoryAgree (base := base) e.stateFrame a (subspan fits h)

theorem publicTrace {base : Val} {s t : Cpu} {extent : Nat} {g : Geometry}
    (es : Entry base s extent g) (et : Entry base t extent g)
    (state : s.regs.rdi = t.regs.rdi) (arg : s.regs.rsi = t.regs.rsi) (out : s.regs.rdx = t.regs.rdx)
    (stack : s.regs.rsp = t.regs.rsp) (h : handle s = handle t)
    (record : ∀ off, off + 8 ≤ extent → off % 8 = 0 → wordAt s off = wordAt t off) :
    trace base s g = trace base t g := by
  have fp : frame s = frame t := by rw [frame, frame, stack]
  have ptr : resultSlot s = resultSlot t := by rw [resultSlot, resultSlot, fp]
  have sp : pushed s = pushed t := by rw [pushed, pushed, fp]
  have nested : Stream.X86_64.trace (leaf base) (invoke s) g =
      Stream.X86_64.trace (leaf base) (invoke t) g := by
    rw [invoke_staged es, invoke_staged et]
    have eq : Slot.X86_64.handle (traceState (staged base s 5)) =
        Slot.X86_64.handle (traceState (staged base t 5)) :=
      (readAgree (stagedMemoryAgree (base := base) es.inputFrame)).trans
        (h.trans (readAgree (stagedMemoryAgree (base := base) et.inputFrame)).symm)
    apply Stream.X86_64.trace_public (leaf base) (staged base s 5) (staged base t 5) g state arg ptr sp eq
    intro inRange
    obtain ⟨off, fits, aligned, word⟩ := Slot.indexed_offset _ (Stream.valid_slot es.valid) _ inRange
    rw [Slot.X86_64.header, Slot.X86_64.header, ← eq, word, beforeHeader es fits,
      beforeHeader et fits, record off fits aligned]
  obtain ⟨same, fields⟩ := sameChoice es.valid h record
  change live s g = live t g at same
  change live t g ≠ 0 → ∀ f, f % 8 = 0 → f + 8 ≤ Stream.stride →
    wordAt s (live t g + f) = wordAt t (live t g + f) at fields
  have path : suffixPath s g = suffixPath t g := by
    simp only [suffixPath, same]
    by_cases missing : live t g = 0
    · simp only [missing, if_true]
    · rw [fields missing kindField (by decide) (by decide), fields missing flagsField (by decide) (by decide)]
  simp only [trace, prefixTrace, nested, suffixTrace, path, fp, ptr, out, same, state, stack]

end Libp2p.AppStream.X86_64
