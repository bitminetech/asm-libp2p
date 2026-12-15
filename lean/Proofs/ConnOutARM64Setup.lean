import Proofs.ConnOutARM64Memory

namespace Libp2p.ConnOut.ARM64
open Arm64
open MsPut.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t : State} {q : Request}

def Kept (s t : State) : Prop :=
  ∀ i : BitVec 5, 16 ≤ i.toNat → i ≠ 29#5 → i ≠ 30#5 → i ≠ 31#5 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

structure Fixed (s t : State) : Prop where
  live : t.status = .Running
  stack : t.sp = frame s
  other : ambient t = ambient {s with sp := frame s}
  regs : Kept s t

structure MsArgs (b : Word) (s t : State) : Prop extends Fixed s t where
  pc : t.pc = b-1568
  memory : t.mem = saved s
  slice : t.readReg64 .x0 = s.readReg64 .x2
  source : t.readReg64 .x1 = s.readReg64 .x1
  buffer : t.readReg64 .x2 = frame s+32
  link : t.readReg64 .lr = b+24

structure Framed (b : Word) (s t : State) (q : Request) : Prop extends Fixed s t where
  pc : t.pc = b+24
  memory : t.mem = stage s q

structure NoiseArgs (b : Word) (s t : State) (q : Request) : Prop extends Fixed s t where
  pc : t.pc = b-14656
  memory : t.mem = stage s q
  conn : t.readReg64 .x0 = s.readReg64 .x0
  size : t.readReg64 .x1 = frame s+32
  output : t.readReg64 .x2 = frame s+24
  link : t.readReg64 .lr = b+40

open PeerEvict.ARM64 (spAlignedOf)
def pre : List (Fin 26) := [0,1,2,3,4,5]

theorem init (e : CallBoundary b s q) :
    ∃ t, Segment b s (initial b s) t ∧ MsArgs b s t := by
  have im := loaded e (spillStable s) (fun _ => Or.inl)
  have im' := loaded e (savedStable s) (fun _ => Or.inl)
  have a := spAlignedOf s e.stackAlignment
  have d := spAlignedOf ({s with sp := frame s} : State) (frameAlignment e)
  have g0 := (stackRW e 0 (by decide)).2
  have g1 := (stackRW e 8 (by decide)).2
  have g2 := ((spillStable s).2.2.1 _ _).trans (stackRW e 16 (by decide)).2
  simp [saved,spills,frame,address,State.spAligned,State.readReg64,Reg.x29,Reg.lr,
    Reg.x0,RegFile.read] at im im' a d g0 g1 g2
  have loc : Located b s pre := by
    simp [pre,Located,allowed,scalar,address,r64,State.setMem,State.setPC,State.writeReg64,
      State.spAligned,Reg.lr,Reg.x29,Reg.x0,State.readReg64,RegFile.read,RegFile.write,
      e.start,e.running,e.code,a,d,im,im',g0,g1,g2]
  have recd : trace b s pre = initial b s := by
    simp [pre,trace,initial,scalar,frame,address,r64,accesses,instructions,MsPut.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,
      evalAddrMode,e.start,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  refine ⟨_,recd ▸ loc.run,?_⟩
  apply MsArgs.mk
  · apply Fixed.mk
    · exact e.running
    · rfl
    · rfl
    intro i hi h29 h30 h31
    have small (k : BitVec 5) (h : k.toNat < 16) : i ≠ k := by intro eq; subst i; omega
    simp [roll,pre,scalar,address,r64,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      Reg.x29,Reg.lr,RegFile.read,RegFile.write,h29,h30,h31,small 0#5 (by decide),small 2#5 (by decide),
      small 6#5 (by decide),small 7#5 (by decide)]
  all_goals simp [roll,pre,scalar,address,r64,State.setPC,State.setMem,State.writeReg64,State.readReg64,
    Reg.x29,Reg.lr,RegFile.read,RegFile.write,frame,spills,saved]

end Libp2p.ConnOut.ARM64
