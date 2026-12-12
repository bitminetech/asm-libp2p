import Proofs.OnAppScoreX86_64Properties

namespace Libp2p.OnAppScore.X86_64

open X86
open MplexHeader (Disjoint Span)
open MplexHeader.X86_64.Memory (Agree)

variable [placement : Placement] [peerPlacement : Peer.X86_64.Placement]

set_option linter.unusedSimpArgs false
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

omit placement peerPlacement in
private theorem stack_access (s : Cpu) (g : Peer.Geometry) (extent : Nat) (write : Bool)
    (offset : Nat) (within : offset < (if write then 153 else 161)) :
    Authorized s g extent write (stack s + BitVec.ofNat 64 offset) 8 :=
  .inl ⟨rfl,⟨offset,within,rfl⟩⟩

omit placement peerPlacement in
private theorem setup_access {base s extent g event} (h : event ∈ setupTrace base s)
    {w p n} (access : (w,p,n) ∈ event.2) : Authorized s g extent w p n := by
  simp only [setupTrace,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_singleton,List.not_mem_nil] at access
  all_goals cases access
  · exact (frame_from_stack s 32).symm ▸ stack_access s g extent true 136 (by decide)
  · exact (frame_from_stack s 40).symm ▸ stack_access s g extent true 144 (by decide)
  · exact (child_from_stack s).symm ▸ stack_access s g extent true 96 (by decide)

omit placement peerPlacement in
private theorem tail_access {base s extent g event} (h : event ∈ tailTrace base s g)
    {w p n} (access : (w,p,n) ∈ event.2) : Authorized s g extent w p n := by
  simp only [tailTrace,List.mem_append,or_assoc] at h
  rcases h with initial | conditional | finish
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at initial
    rcases initial with rfl | rfl | rfl <;> simp only [List.mem_singleton,List.not_mem_nil] at access
    cases access
    exact (output_from_stack s).symm ▸ stack_access s g extent false 152 (by decide)
  · split at conditional
    · simp at conditional
    next hit =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at conditional
      rcases conditional with rfl | rfl | rfl | rfl <;> simp only [List.mem_singleton] at access <;> cases access
      · exact (frame_from_stack s 32).symm ▸ stack_access s g extent false 136 (by decide)
      · exact (frame_from_stack s 40).symm ▸ stack_access s g extent false 144 (by decide)
      · exact .inr (.inl ⟨rfl,.inr (.inl rfl)⟩)
      · exact .inr (.inl ⟨rfl,hit,rfl⟩)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at finish
    rcases finish with rfl | rfl | rfl <;> simp only [List.mem_singleton,List.not_mem_nil] at access
    cases access
    exact (caller_word s).symm ▸ stack_access s g extent false 160 (by decide)

theorem footprint {base s extent g event} (e : Entry base s extent g) (h : event ∈ fullTrace base s g)
    {w p n} (seen : (w,p,n) ∈ event.2) : Authorized s g extent w p n := by
  simp only [fullTrace,List.mem_append,or_assoc] at h
  rcases h with a | b | c
  · exact setup_access a seen
  · have access := Peer.X86_64.footprint (compose_peer e) b seen
    rcases access with ⟨rfl,data⟩ | ⟨rfl,rfl,off,bound,align,address⟩
    · cases w
      · rcases data with arg | lo | field
        · exact .inr (.inl ⟨rfl,.inl arg⟩)
        · have frame : Peer.X86_64.privateStack (ready base s) = stack s := stack_child s
          rw [frame] at lo
          obtain ⟨i,within,eq⟩ := lo
          exact .inl ⟨rfl,⟨i,by change i < 161; omega,eq⟩⟩
        · exact .inr (.inl ⟨rfl,.inr (.inr field)⟩)
      · rcases data with out | lo
        · change p = output s at out
          rw [out,output_from_stack]
          exact stack_access s g extent true 152 (by decide)
        · have frame : Peer.X86_64.privateStack (ready base s) = stack s := stack_child s
          rw [frame] at lo
          obtain ⟨i,within,eq⟩ := lo
          exact .inl ⟨rfl,⟨i,by change i < 153; omega,eq⟩⟩
    · exact .inr (.inr ⟨rfl,rfl,off,bound,align,address⟩)
  · exact tail_access c seen

theorem outside {base s extent g} (e : Entry base s extent g) (a : Val)
    (privateArea : ¬ Span (stack s) 160 a)
    (allowed : result s g = 0 ∨ ¬ Span (scoreAddress s g) 8 a) :
    (finalState base s g).mem.read a = s.mem.read a := by
  have narrow (j : Nat) (fits : j+8 ≤ 160) :
      Disjoint a 1 (stack s + BitVec.ofNat 64 j) 8 := by
    rintro p ⟨i,hi,rfl⟩ area
    have zero : i = 0 := by omega
    subst i
    exact privateArea (by simpa using MplexHeader.subspan fits area)
  have untouched : (peerMemory base s g).read a = s.mem.read a := by
    have childFrame : Peer.X86_64.privateStack (ready base s) = stack s := stack_child s
    have frameAway : ¬ Span (Peer.X86_64.privateStack (ready base s)) 96 a := by
      rw [childFrame]
      intro h
      obtain ⟨i,hi,eq⟩ := h
      exact privateArea ⟨i,by omega,eq⟩
    have outAway : ¬ Span (ready base s).regs.rdx 8 a := by
      change ¬ Span (output s) 8 a
      rw [output_from_stack]
      exact fun h => privateArea (MplexHeader.subspan (offset := 152) (by decide) h)
    have child : (peerMemory base s g).read a = (before base s).read a :=
      Peer.X86_64.outside (base := leaf base) (g := g) frameAway outAway
    have initial : Agree (before base s) s.mem a 1 := by
      change Agree (((s.mem.writeSize .q (frame s + 32#64) (node s)).writeSize .q
        (frame s + 40#64) (input s)).writeSize .q (childSP s) (base + 24)) s.mem a 1
      rw [frame_from_stack s 32,frame_from_stack s 40,child_from_stack s]
      exact ((Agree.writeWord (fun _ _ => rfl) (narrow 136 (by decide))).writeWord
        (narrow 144 (by decide))).writeWord (narrow 96 (by decide))
    exact child.trans (initial a ⟨0,by decide,by simp⟩)
  rw [(serial e).2.2.2.2.2,updated]
  split
  · exact untouched
  next hit =>
    have eq := VarintPut.X86_64.writeN_frame (peerMemory base s g) (scoreAddress s g) a (bits s) 8
      (fun i bound address => allowed.resolve_left hit ⟨i,bound,address⟩)
    exact eq.trans untouched

end Libp2p.OnAppScore.X86_64
