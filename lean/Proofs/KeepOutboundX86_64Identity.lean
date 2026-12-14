import Requirements.KeepOutboundX86_64Equal

namespace Libp2p.KeepOutbound.X86_64
open X86
open Reference.KeepOutbound
open ListOutbound.X86_64 (Span)
open VarintLength.X86_64 (ambient)
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

theorem safeWords : instructions.all timingSafe = true := by decide +kernel
theorem safeLeaf : ListOutbound.X86_64.instructions.all timingSafe = true := by decide +kernel

variable {base : Val} {tr tr' : List Event} {s t u : Cpu} {ev ev' : Event}

inductive Single (base : Val) : Cpu → Cpu → Event → Prop where
  | body {s : Cpu} {op : Instr} (index : Fin offsets.length)
      (pc : s.rip = base + BitVec.ofNat 64 offsets[index.val]!)
      (ident : instructions[index.val]! = op)
      (running : s.ms = none)
      (fetched : fetch base s = some op) :
      Single base s (step op s) (observe s op)
  | lookup {s t e} (h : ListOutbound.X86_64.ObservedStep (outboundBase base) s t e) :
      Single base s t e

theorem Single.cons (one : Single base s t ev) (rest : Retires base tr t u) :
    Retires base (ev::tr) s u := by
  cases one with
  | body i pc id live f => exact .body i pc id live f rfl rfl rest
  | lookup h => exact .lookup h rest

theorem Retires.peel (r : Retires base (ev::tr) s u) :
    ∃ t, Single base s t ev ∧ Retires base tr t u := by
  cases r with
  | body i pc id live f eff obs rest =>
    cases eff
    cases obs
    exact ⟨_,.body i pc id live f,rest⟩
  | lookup h rest => exact ⟨_,.lookup h,rest⟩

theorem lookup_pc {op : Instr} (f : ListOutbound.X86_64.fetch base s = some op) :
    Span base ListOutbound.X86_64.image.length s.rip := by
  have bound : ∀ i ∈ ListOutbound.X86_64.offsets, i < ListOutbound.X86_64.image.length := by decide +kernel
  simp only [ListOutbound.X86_64.fetch] at f
  split at f
  · rename_i h
    exact ⟨_,bound _ h,by rw [BitVec.ofNat_toNat];bv_omega⟩
  · contradiction

theorem body_pc (i : Fin offsets.length) (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val]!) :
    Span base image.length s.rip := by
  have bound : ∀ j : Fin offsets.length, offsets[j.val]! < image.length := by decide +kernel
  exact ⟨_,bound i,pc⟩

theorem apart {x : Val} (h : Span base image.length x)
    (g : Span (outboundBase base) ListOutbound.X86_64.image.length x) : False := by
  obtain ⟨i,hi,rfl⟩ := h
  obtain ⟨j,hj,h⟩ := g
  change i < 280 at hi
  change j < 37 at hj
  unfold outboundBase at h
  bv_omega

theorem Single.deterministic (a : Single base s t ev) (b : Single base s u ev') :
    t = u ∧ ev = ev' := by
  cases a with
  | body i pc _ _ f =>
    cases b with
    | body _ _ _ _ f' =>
      obtain rfl := Option.some.inj (f.symm.trans f')
      exact ⟨rfl,rfl⟩
    | lookup h =>
      cases h with
      | exec _ _ f' => exact (apart (body_pc i pc) (lookup_pc f')).elim
  | lookup h =>
    cases h with
    | exec _ _ f =>
      cases b with
      | body i pc _ _ _ => exact (apart (body_pc i pc) (lookup_pc f)).elim
      | lookup h' =>
        cases h' with
        | exec _ _ f' =>
          rw [Option.some.inj (f.symm.trans f')]
          exact ⟨rfl,rfl⟩

theorem Single.located {c : Context} (h : Single c.base s t ev) :
    CodeByte c s.rip ∧ ev.1 = s.rip := by
  cases h with
  | body i pc _ _ _ => exact ⟨.inl (body_pc i pc),rfl⟩
  | lookup g =>
    cases g with
    | exec _ _ f => exact ⟨.inr (lookup_pc f),rfl⟩

variable {c : Context}

theorem Retires.sites (r : Retires c.base tr s t) : ∀ e ∈ tr, CodeByte c e.1 := by
  induction tr generalizing s with
  | nil => simp
  | cons e tr ih =>
    obtain ⟨u,h,g⟩ := r.peel
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · rw [h.located.2];exact h.located.1
    · exact ih g _ hx

theorem Retires.unique (r : Retires c.base tr s t) (r' : Retires c.base tr' s u)
    (pc : t.rip = u.rip) (outside : ¬CodeByte c t.rip) : t = u ∧ tr = tr' := by
  induction tr generalizing s tr' with
  | nil =>
    cases r
    cases tr' with
    | nil => cases r'; exact ⟨rfl,rfl⟩
    | cons =>
      obtain ⟨_,h,_⟩ := r'.peel
      exact (outside h.located.1).elim
  | cons e tr ih =>
    obtain ⟨v,h,g⟩ := r.peel
    cases tr' with
    | nil => cases r'; exact (outside (pc.symm ▸ h.located.1)).elim
    | cons =>
      obtain ⟨_,h',g'⟩ := r'.peel
      obtain ⟨rfl,rfl⟩ := h.deterministic h'
      obtain ⟨rfl,rfl⟩ := ih g g'
      exact ⟨rfl,rfl⟩

end Libp2p.KeepOutbound.X86_64
