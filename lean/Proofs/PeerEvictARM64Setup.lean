import Proofs.PeerEvictARM64Memory

namespace Libp2p.PeerEvict.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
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

structure Invariant (b : Word) (s t : State) (q : Request) (n : Nat)  : Prop extends Fixed s t where
  pc : t.pc = b+24
  memory : t.mem = spills s
  shape : t.readReg64 .x0 = s.readReg64 .x0
  rows : t.readReg64 .x1 = s.readReg64 .x1
  peers : t.readReg64 .x2 = s.readReg64 .x2
  output : t.readReg64 .x3 = s.readReg64 .x3
  count : t.readReg64 .x4 = BitVec.ofNat 64 n
  best : t.readReg64 .x5 = number (winner q n)
  least : t.readReg64 .x6 = expiry q (winner q n)
  stride : t.readReg64 .x7 = 184

def pre : List (Fin 29) := [0,1,2,3,4,5]

theorem init (e : CallBoundary b s q) :
    ∃ t, Segment b s (initial b s) t ∧ Invariant b s t q q.count := by
  have im := loaded e (saved s)
  have a := spAlignedOf s e.stackAlignment
  have d := spAlignedOf ({s with sp := frame s} : State) (frameAlignment e)
  have g0 := (e.stack 0 (by decide)).2
  have g1 := (e.stack 1 (by decide)).2
  have g2 := (saved s).2.1 _ _ (e.header 1 (by decide))
  have val := (stableHeader e (saved s)).2
  simp [spills,frame,State.spAligned,State.readReg64,Reg.x29,Reg.lr,RegFile.read] at im a d g0 g1 g2 val
  have loc : Located b s pre := by
    simp [pre,Located,allowed,scalar,address,r64,State.setMem,State.setPC,State.writeReg64,
      State.spAligned,Reg.lr,Reg.x29,State.readReg64,RegFile.read,RegFile.write,
      e.start,e.running,e.code,a,d,im,g0,g1,g2]
  have recd : trace b s pre = initial b s := by
    simp [pre,trace,initial,scalar,frame,address,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,
      evalAddrMode,e.start,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  refine ⟨_,recd ▸ loc.run,?_⟩
  apply Invariant.mk
  · apply Fixed.mk
    · exact e.running
    · rfl
    · rfl
    intro i hi h29 h30 h31
    have small (k : BitVec 5) (h : k.toNat < 16) : i ≠ k := by intro eq; subst i; omega
    simp [roll,pre,scalar,address,r64,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      Reg.x29,Reg.lr,RegFile.read,RegFile.write,h29,h30,h31,small 4#5 (by decide),small 5#5 (by decide),
      small 6#5 (by decide),small 7#5 (by decide)]
  all_goals simp [roll,pre,scalar,address,r64,State.setPC,State.setMem,State.writeReg64,State.readReg64,
    Reg.x29,Reg.lr,RegFile.read,RegFile.write,frame,spills,val,winner_last,expiry,number]

end Libp2p.PeerEvict.ARM64
