import Proofs.OnSentX86_64Resume
import Requirements.OnSentX86_64Equal

namespace Libp2p.OnSent.X86_64

open X86
open MplexHeader (Span Disjoint subspan)

theorem wrapperLocation {base : Val} {s : Cpu} {i : Fin 22} (pc : s.rip = site base i.val) :
    Span base image.length (Conn.X86_64.observation s instructions[i.val]!).1 := by
  have bound : ∀ k : Fin 22, offsets[k.val]! < 90 := by decide +kernel
  have observed (ins : Instr) : (Conn.X86_64.observation s ins).1 = s.rip := by
    cases ins with
    | mk op n =>
      cases op <;> try rfl
      case call target => cases target <;> rfl
  exact ⟨offsets[i.val]!, bound i, (observed _).trans pc⟩

theorem Step.parts {base : Val} {s t : Cpu} {event : Event} (r : Step base s t event) :
    (Span base image.length event.1 ∧ ∃ ins, fetch base s = some ins ∧ t = step ins s) ∨
    Conn.X86_64.Step (conn base) s t event := by
  cases r with
  | caller i _ pc fetched => exact .inl ⟨wrapperLocation pc, _, fetched, rfl⟩
  | callee st => exact .inr st

theorem exclusive {base : Val} {s t u : Cpu} {extent : Nat} {g : Conn.Geometry} {event : Event}
    (e : Entry base s extent g) (hit : Span base image.length event.1)
    (callee : Conn.X86_64.Step (conn base) t u event) : False := by
  rcases callee.location with h | h
  · exact e.wrapperLookup _ hit h
  · exact e.wrapperSlot _ hit h

theorem unique {base : Val} {s t u v : Cpu} {extent : Nat} {g : Conn.Geometry} {events : List Event}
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
        · exact st.unique e.codeSeparate st'
      subst j
      exact ih after

theorem noEarly {base : Val} {s t u : Cpu} {extent : Nat} {g : Conn.Geometry} {events : List Event}
    (e : Entry base s extent g) (run : Retires base events t u) (event : Event)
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

end Libp2p.OnSent.X86_64
