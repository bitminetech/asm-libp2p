import Proofs.StreamResetX86_64Call

namespace Libp2p.StreamReset.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}

theorem segment_unique {r : Rights} {b : Val} {s t u : Cpu} {xs ys : List Observation}
    (h : Segment r b s xs t) (g : Segment r b s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | stop => cases g <;> simp_all
  | next i pc live fetch grant exec rest ih =>
    cases g with
    | stop => simp at len
    | next j _ _ fetch' _ _ rest' =>
      have same := Option.some.inj (fetch.symm.trans fetch')
      rw [← same] at rest'
      exact ih rest' (Nat.succ.inj len)

theorem leaf_unique {r : Rights} {b : Val} {s t u : Cpu} {xs ys : List Observation}
    (h : HeapFree.X86_64.Segment r b s xs t) (g : HeapFree.X86_64.Segment r b s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | stop => cases g <;> simp_all
  | next i pc live fetch grant exec rest ih =>
    cases g with
    | stop => simp at len
    | next j _ _ fetch' _ _ rest' =>
      have same := Option.some.inj (fetch.symm.trans fetch')
      rw [← same] at rest'
      exact ih rest' (Nat.succ.inj len)


variable {h : Node} {xs : List Node}

theorem backEq : 62#64 + back = 20#64 := by decide +kernel

private theorem jump (s v : Cpu) (b delta : Val) (add : 62#64 + delta = 20#64)
    (can : canonical (b+20#64) = true)
    (stack : v.regs.rsp = slot s) (pc : v.rip = b+50) (live : v.ms = none)
    (value : v.mem.readSize .q (slot s+8#64) = s.regs.rdi) (stream : v.mem.readSize .q (slot s+16#64) = record s.regs.rdi q) (regs : Kept s v) :
    let w := effectWith delta 15 (effectWith delta 14 (effectWith delta 13 v))
    Kept s w ∧ w.regs.rdi = s.regs.rdi ∧ w.regs.rcx = record s.regs.rdi q ∧ w.mem = v.mem ∧
      w.rip = b+20 ∧ w.ms = none ∧ w.regs.rsp = slot s := by
  simp [effectWith,add,load,Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setRipChecked,
    Value.writeView,BitVec.add_assoc,stack,pc,live,value,stream,can]
  exact regs

theorem resumeLoop (e : Boundary r b s q) (d : ReadyAt b s t q (h::xs))
    (a : Args b s t u q h xs) {v : Cpu} (abi : HeapFree.X86_64.Preserved u v)
    (mem : v.mem = HeapFree.X86_64.result u h) (foot : HeapFree.X86_64.Footprint u v h) :
    ∃ w, Segment r b v (resume b s) w ∧ ReadyAt b s w q xs ∧
      w.mem = release write (marshal b s) s.regs.rdi q h xs t.mem := by
  have z := d.atHead.1 h List.mem_cons_self
  have st : Stable (dirty s q) (spills s q) v.mem := by
    intro x hx
    refine (foot x ?_).trans ?_
    · rintro ⟨i,si,h⟩
      rw [a.state] at h
      exact hx (.inl (wordInside (z.slot si) h))
    rw [a.memory]
    exact edited e d _ hx
  rw [HeapFree.X86_64.result,a.state,a.memory] at mem
  have ah : AtHead q s.regs.rdi xs (read v.mem) := by
    rw [mem]
    exact (laws e).tail e.valid d.atHead (scratch e _ _)
  have im := loaded e (stable st)
  have stack : v.regs.rsp = slot s := by rw [abi.2.2.1,a.stack,slotEq]
  have pc : v.rip = b+50 := abi.2.1.trans (target a)
  have live := abi.2.2.2
  have value : v.mem.readSize .q (slot s+8#64) = s.regs.rdi := by
    refine (st.read (p:=slot s+8) ?_).trans ?_
    · rintro x hx (l|l|l)
      · exact e.disjoint _ l (top hx)
      · rw [slotEq] at hx
        obtain ⟨i,hi,rfl⟩ := hx
        obtain ⟨j,hj,eq⟩ := l
        bv_omega
      · obtain ⟨i,hi,rfl⟩ := hx
        obtain ⟨j,hj,eq⟩ := l
        bv_omega
    have u : Stable (Region (slot s+16) 8) (initialFrame s) (spills s q) := by
      unfold spills write
      exact Stable.word (p:=slot s+16) (v:=record s.regs.rdi q) (m:=initialFrame s) (n:=initialFrame s)
        (fun _ _ => rfl) (fun _ h => h)
    have rd : (initialFrame s).readSize .q (slot s+8) = s.regs.rdi := by
      unfold initialFrame write; exact readStored _ _ _
    refine (u.read (p:=slot s+8) ?_).trans rd
    rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
    bv_omega
  have stream : v.mem.readSize .q (slot s+16#64) = record s.regs.rdi q := by
    refine (st.read (p:=slot s+16) ?_).trans ?_
    rotate_left
    · unfold spills write; exact readStored _ _ _
    rintro x hx (l|l|l)
    · exact e.disjoint _ l (topSlot hx)
    · rw [slotEq] at hx
      obtain ⟨i,hi,rfl⟩ := hx
      obtain ⟨j,hj,eq⟩ := l
      bv_omega
    · obtain ⟨i,hi,rfl⟩ := hx
      obtain ⟨j,hj,eq⟩ := l
      bv_omega
  let path : List (Fin 25) := [13,14,15]
  have loc : Located b v path := by
    simp [path,Located,offsets,effect,effectWith,load,Cpu.setReg,Regs.set,Cpu.setRip,
      Value.writeView,BitVec.add_assoc,stack,pc,live,im]
  have recd : trace v path = resume b s := by
    simp [path,resume,trace,offsets,effect,effectWith,load,observationAt,instructions,sites,
      Cpu.setReg,Regs.set,Cpu.setRip,Value.writeView,BitVec.add_assoc,stack,pc]
  have proof : Kept s (roll v path) ∧
      (roll v path).regs.rdi = s.regs.rdi ∧ (roll v path).regs.rcx = record s.regs.rdi q ∧ (roll v path).mem = v.mem ∧
      (roll v path).rip = b+20 ∧ (roll v path).ms = none ∧ (roll v path).regs.rsp = slot s :=
    jump (q:=q) s v b back backEq e.loopTarget stack pc live value stream (keptTrans a.regs abi.1)
  have run := loc.run e.code (by
    rw [recd]; simp [resume,permits];exact ⟨(e.stack _ (.inr (.inr (.inl rfl)))).1,(e.stack _ (.inr (.inr (.inr rfl)))).1⟩)
  obtain ⟨pres,pt,rc,m,rip,ms,sp⟩ := proof
  exact ⟨_,recd ▸ run,⟨rip,ms,m.symm ▸ st,pres,sp,pt,rc,m.symm ▸ ah⟩,m.trans mem⟩

end Libp2p.StreamReset.X86_64
