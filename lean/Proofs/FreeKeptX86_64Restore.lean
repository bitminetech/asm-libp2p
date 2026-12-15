import Proofs.FreeKeptX86_64Call

namespace Libp2p.FreeKept.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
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

theorem backEq : 52#64 + back = 9#64 := by decide +kernel

private theorem jump (s v : Cpu) (b delta : Val) (add : 52#64 + delta = 9#64)
    (can : canonical (b+9#64) = true)
    (stack : v.regs.rsp = slot s) (pc : v.rip = b+45) (live : v.ms = none)
    (value : v.mem.readSize .q (slot s+8#64) = s.regs.rdi) (regs : Kept s v) :
    let w := effectWith delta 11 (effectWith delta 10 v)
    Kept s w ∧ w.regs.rdi = s.regs.rdi ∧ w.mem = v.mem ∧
      w.rip = b+9 ∧ w.ms = none ∧ w.regs.rsp = slot s := by
  simp [effectWith,add,load,Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setRipChecked,
    Value.writeView,BitVec.add_assoc,stack,pc,live,value,can]
  exact regs

theorem resumeLoop (e : Boundary r b s q) (d : ReadyAt b s t q (h::xs))
    (a : Args b s t u h xs) {v : Cpu} (abi : HeapFree.X86_64.Preserved u v)
    (mem : v.mem = HeapFree.X86_64.result u h) (foot : HeapFree.X86_64.Footprint u v h) :
    ∃ w, Segment r b v (resume b s) w ∧ ReadyAt b s w q xs ∧
      w.mem = release write (marshal b s) s.regs.rdi h xs t.mem := by
  have z := d.atHead.1 h List.mem_cons_self
  have st : Stable (dirty s q) (spills s) v.mem := by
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
  have pc : v.rip = b+45 := abi.2.1.trans (target a)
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
    unfold spills write
    exact readStored _ _ _
  let path : List (Fin 15) := [10,11]
  have loc : Located b v path := by
    simp [path,Located,offsets,effect,effectWith,load,Cpu.setReg,Regs.set,Cpu.setRip,
      Value.writeView,BitVec.add_assoc,stack,pc,live,im]
  have recd : trace v path = resume b s := by
    simp [path,resume,trace,offsets,effect,effectWith,load,observationAt,instructions,sites,
      Cpu.setReg,Regs.set,Cpu.setRip,Value.writeView,BitVec.add_assoc,stack,pc]
  have proof : Kept s (roll v path) ∧
      (roll v path).regs.rdi = s.regs.rdi ∧ (roll v path).mem = v.mem ∧
      (roll v path).rip = b+9 ∧ (roll v path).ms = none ∧ (roll v path).regs.rsp = slot s :=
    jump s v b back backEq e.loopTarget stack pc live value (keptTrans a.regs abi.1)
  have run := loc.run e.code (by
    rw [recd]; simp [resume,permits];exact (e.stack _ (.inr (.inr rfl))).1)
  obtain ⟨pres,pt,m,rip,ms,sp⟩ := proof
  exact ⟨_,recd ▸ run,⟨rip,ms,m.symm ▸ st,pres,sp,pt,m.symm ▸ ah⟩,m.trans mem⟩

theorem finish (e : Boundary r b s q) (a : ReadyAt b s t q []) :
    ∃ f, Segment r b t (exitPath b s) f ∧ Preserved s f ∧ f.regs.rax = 0#64 ∧
      f.mem = t.mem ∧ Footprint s f q := by
  have st := stable a.memory
  have im := loaded e st
  have readRet := st.read (p := s.regs.rsp) (fun _ j z => (e.separate _ z).2.2.1 j)
  have can := e.canonicalRet
  simp only [ret] at can
  have sp : slot s + 24#64 = s.regs.rsp := BitVec.sub_add_cancel _ _
  have exit : canonical (b+52#64) = true := e.exitTarget
  have first : t.mem.readSize .q (s.regs.rdi+1984#64) = 0#64 := a.atHead.2.1
  let path : List (Fin 15) := [2,3,4,12,13,14]
  have proof : Located b t path ∧ trace t path = exitPath b s ∧ Preserved s (roll t path) ∧
      (roll t path).regs.rax = 0#64 ∧ (roll t path).mem = t.mem := by
    simp [path,exitPath,Preserved,roll,trace,Located,offsets,effect,effectWith,store,load,
      observationAt,instructions,sites,Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.writeView,BitVec.add_assoc,sp,a.stack,a.pc,a.live,a.state,im,readRet,ret,can,first,
      ShellSize.X86_64.testZero,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Cpu.undefBit,Regs.get,exit]
    exact ⟨a.regs,by decide⟩
  have run := proof.1.run e.code (by
    rw [proof.2.1]; simp [exitPath,permits,e.readReturn]
    exact (e.grants _ (keptSlot e.valid)).1)
  obtain ⟨pres,x,m⟩ := proof.2.2
  exact ⟨_,proof.2.1 ▸ run,pres,x,m,by unfold Footprint; rw [m]; exact st⟩

end Libp2p.FreeKept.X86_64
