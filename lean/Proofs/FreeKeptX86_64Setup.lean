import Proofs.FreeKeptX86_64Memory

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


variable {h : Node} {xs : List Node}

structure ReadyAt (b : Val) (s t : Cpu) (q : Request) (xs : List Node) : Prop where
  pc : t.rip = b+9
  live : t.ms = none
  memory : Stable (dirty s q) (spills s) t.mem
  regs : Kept s t
  stack : t.regs.rsp = slot s
  state : t.regs.rdi = s.regs.rdi
  atHead : AtHead q s.regs.rdi xs (read t.mem)

def saved (b : Val) (s t : Cpu) (h : Node) (xs : List Node) :=
  marshal b s (write t.mem (s.regs.rdi+1984) (head xs)) h.offset

structure Args (b : Val) (s t u : Cpu) (h : Node) (xs : List Node) : Prop where
  pc : u.rip = b-88784
  live : u.ms = none
  memory : u.mem = saved b s t h xs
  regs : Kept s u
  stack : u.regs.rsp = frame s
  state : u.regs.rdi = s.regs.rdi
  request : u.regs.rsi = slot s

theorem init (e : Boundary r b s q) :
    ∃ t, Segment r b s (entry b s) t ∧ ReadyAt b s t q q.nodes ∧ t.mem = spills s := by
  let pre : List (Fin 15) := [0,1]
  have loc : Located b s pre := by
    simp [pre,Located,offsets,effect,effectWith,store,load,instructions,sites,Cpu.setReg,Regs.set,
      Cpu.setFlags,Cpu.setRip,Value.writeView,BitVec.add_assoc,e.entry,e.live,e.codeImage]
  have recd : trace s pre = entry b s := by
    simp [pre,entry,roll,trace,offsets,effect,effectWith,store,load,observationAt,instructions,sites,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,slot,e.entry]
  have run := loc.run e.code (by
    rw [recd]; simp [entry,permits]
    exact (e.stack _ (.inr (.inr rfl))).2)
  refine ⟨roll s pre,recd ▸ run,⟨?_,e.live,fun _ _ => rfl,?_,rfl,rfl,initial e⟩,rfl⟩
  all_goals simp [pre,roll,effect,effectWith,store,Kept,Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,
      Value.writeView,BitVec.add_assoc,e.entry]

theorem setup (e : Boundary r b s q) (a : ReadyAt b s t q (h::xs)) :
    ∃ u, Segment r b t (before b s h) u ∧ Args b s t u h xs := by
  let pre : List (Fin 15) := [2,3,4,5,6,7,8,9]
  have st := stable a.memory
  have w := st.word (p:=s.regs.rdi+1984) (v:=head xs) (fun _ z => .inr (wordInside (keptSlot e.valid) z))
  have z := w.word (p:=slot s) (v:=h.offset) (fun _ l => .inl (high l))
  have im := loaded e st
  have im2 := loaded e w
  have im3 := loaded e z
  have target := e.canonicalLeaf
  have mem := a.atHead.1 h List.mem_cons_self
  have nz : h.offset ≠ 0#64 := mem.nonzero
  have first : t.mem.readSize .q (s.regs.rdi+1984) = h.offset := a.atHead.2.1
  have next := a.atHead.next
  simp [read,BitVec.add_assoc,BitVec.sub_eq_add_neg] at im2 im3 target next first
  have loc : Located b t pre := by
    simp [pre,Located,offsets,effect,effectWith,store,load,instructions,sites,Cpu.setReg,Regs.set,
      Cpu.setFlags,Cpu.setRip,Value.writeView,BitVec.add_assoc,a.pc,a.stack,a.state,a.live,im,
      BitVec.sub_eq_add_neg,im2,im3,heapDelta,first,next,nz,ShellSize.X86_64.testZero,
      Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Cpu.undefBit,Regs.get,target]
  have recd : trace t pre = before b s h := by
    simp [pre,before,roll,trace,offsets,effect,effectWith,store,load,observationAt,instructions,sites,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,frame,slot,first,next,nz,
      BitVec.sub_eq_add_neg,BitVec.add_assoc,a.pc,a.stack,a.state,ShellSize.X86_64.testZero,
      Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Cpu.undefBit,Regs.get]
  have grants := e.grants _ (keptSlot e.valid)
  have link := (e.grants _ mem.next).1
  rw [←mem.address] at link
  have run := loc.run e.code (by
    rw [recd]; simp [before,permits]
    exact ⟨grants.1,link,grants.2,(e.stack _ (.inr (.inl rfl))).2,(e.stack _ (.inl rfl)).2⟩)
  refine ⟨_,recd ▸ run,?_⟩
  have regs := a.regs
  simp [Kept] at regs
  constructor
  all_goals simp [pre,roll,offsets,effect,effectWith,store,load,callEffect,Kept,heapDelta,
    Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,BitVec.add_assoc,a.pc,a.live,a.stack,a.state,
    saved,marshal,write,BitVec.sub_eq_add_neg,first,next,nz,ShellSize.X86_64.testZero,
    Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Cpu.undefBit,Regs.get]
  all_goals first | exact regs | simp [frame,slot,BitVec.sub_eq_add_neg,BitVec.add_assoc]

end Libp2p.FreeKept.X86_64
