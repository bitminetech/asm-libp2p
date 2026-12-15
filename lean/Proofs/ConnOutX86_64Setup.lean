import Proofs.ConnOutX86_64Memory

namespace Libp2p.ConnOut.X86_64
open X86 hiding Region
open MsPut.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}

structure Fixed (s t : Cpu) : Prop where
  live : t.ms = none
  stack : t.regs.rsp = frame s
  regs : Kept s t

structure MsArgs (b : Val) (s t : Cpu) : Prop where
  pc : t.rip = b-1648
  live : t.ms = none
  memory : t.mem = saved b s
  regs : Kept s t
  stack : t.regs.rsp = slot s
  slice : t.regs.rdi = s.regs.rdx
  source : t.regs.rsi = s.regs.rsi
  buffer : t.regs.rdx = frame s+16

structure Framed (b : Val) (s t : Cpu) (q : Request) : Prop extends Fixed s t where
  pc : t.rip = b+24
  memory : t.mem = stage b s q

structure NoiseArgs (b : Val) (s t : Cpu) (q : Request) : Prop where
  pc : t.rip = b-15328
  live : t.ms = none
  memory : t.mem = pending b s q
  regs : Kept s t
  stack : t.regs.rsp = slot s
  conn : t.regs.rdi = s.regs.rdi
  size : t.regs.rsi = frame s+16
  output : t.regs.rdx = frame s+8

def pre : List (Fin 26) := [0,1,2,3,4]

theorem init (e : Boundary r b s q) : ∃ t, Segment r b s (initial b s) t ∧ MsArgs b s t := by
  have im := loaded e (spillStable s) (fun _ => Or.inl)
  have target := msTarget e
  simp [spill,frame,BitVec.sub_eq_add_neg] at im
  have loc : Located b s pre := by
    simp [pre,Located,offsets,effect,effectWith,store,load,instructions,sites,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      BitVec.add_assoc,e.entry,e.live,e.codeImage,BitVec.sub_eq_add_neg,im,msDelta]
    simpa [BitVec.sub_eq_add_neg] using target
  have recd : trace s pre = initial b s := by
    simp [pre,initial,roll,trace,offsets,effect,effectWith,store,load,observationAt,instructions,sites,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,frame,slot,
      BitVec.add_assoc,e.entry]
  have run := loc.run e.code (by
    rw [recd]; simp [initial,permits]
    exact ⟨(topRW e).2,(slotRW e).2⟩)
  refine ⟨_,recd ▸ run,?_⟩
  constructor
  all_goals simp [pre,roll,offsets,effect,effectWith,store,load,callEffect,Kept,msDelta,
    Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
    BitVec.add_assoc,e.entry,e.live,saved,spill,frame,slot,BitVec.sub_eq_add_neg]

theorem getConn (v : Valid q) (s : Cpu) (b : Val) :
    (stage b s q).readSize .q (frame s) = s.regs.rdi := by
  have hw := (refl (Region (slot s) 8) (spill s)).word (p := slot s) (v := b+24) (fun _ => id)
  refine ((stageStable v b s).read ?_).trans ((hw.read ?_).trans (readStored _ _ _))
  · rintro _ ⟨i,hi,rfl⟩ x
    exact addrApart (p := frame s) (i := i) (k := 16) (n := 144) (by decide) (by omega)
      (by omega) (asRegion.mpr x)
  · exact fun _ h => slotAway s ⟨h.choose,by have := h.choose_spec.1; omega,h.choose_spec.2⟩

def mid : List (Fin 26) := [5,6,7,8]

theorem betweenCalls (e : Boundary r b s q) (a : Framed b s t q) :
    ∃ u, Segment r b t (between b s) u ∧ NoiseArgs b s u q := by
  have im := loaded e (stagedStable e.valid b s) (fun _ => Or.inl)
  have target := noiseTarget e
  have loc : Located b t mid := by
    simp [mid,Located,offsets,effect,effectWith,store,load,instructions,sites,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
      BitVec.add_assoc,a.pc,a.live,a.memory,im,noiseDelta]
    simpa [BitVec.sub_eq_add_neg] using target
  have recd : trace t mid = between b s := by
    simp [mid,between,roll,trace,offsets,effect,effectWith,store,load,observationAt,instructions,sites,
      Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,slot,
      BitVec.add_assoc,a.pc,a.stack]
  have run := loc.run e.code (by
    rw [recd]; simp [between,permits]
    exact ⟨(topRW e).1,(slotRW e).2⟩)
  refine ⟨_,recd ▸ run,?_⟩
  have kept := a.regs
  have val := getConn e.valid s b
  simp at val
  constructor
  all_goals simp [mid,roll,offsets,effect,effectWith,store,load,callEffect,noiseDelta,
    Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Value.writeView,Cpu.undefBit,
    BitVec.add_assoc,a.pc,a.live,a.stack,a.memory,pending,slot,BitVec.sub_eq_add_neg,val]
  exact kept

end Libp2p.ConnOut.X86_64
