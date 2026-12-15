import Proofs.ConnOutARM64Writes

namespace Libp2p.ConnOut.ARM64
open Arm64
open MsPut.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request}

structure Cursor (b : Word) (s t : State) (q : Request) (i : Nat) : Prop extends Fixed s t where
  pc : t.pc = b+72
  writes : Stable (delta s q) (stage s q) t.mem
  result : t.readReg64 .x0 = status q
  input : t.readReg64 .x1 = frame s+40
  idx : t.readReg64 .x2 = BitVec.ofNat 64 i
  count : t.readReg64 .x3 = BitVec.ofNat 64 q.message.total
  output : t.readReg64 .x5 = dest (s.readReg64 .x0) q

structure Done (b : Word) (s t : State) (q : Request) : Prop extends Fixed s t where
  pc : t.pc = b+96
  memory : t.mem = expected s q
  result : t.readReg64 .x0 = status q

theorem setup (e : CallBoundary b s q) (a : Resume b s t q) (f : fits q) :
    ∃ u, Segment b t ([(b+40,[])] ++ prepare b s) u ∧ Cursor b s u q 0 ∧ u.mem = booked s q := by
  have h : Stable (delta s q) (stage s q) t.mem := a.memory.symm ▸ altered e.valid s
  have st := mainStable e.valid h
  have im := loaded e st (fun _ => ordinary e.valid)
  have al := spAlignedOf t (a.stack.symm ▸ frameAlignment e)
  have g1 := st.2.1 _ _ (stackRW e 16 (by decide)).1
  have g2 := st.2.1 _ _ (stackRW e 24 (by decide)).1
  have g3 := st.2.1 _ _ (stackRW e 32 (by decide)).1
  have w1 := (unchanged e h 16 (by decide) (by decide)).trans (getConn e.valid s)
  have w2 : t.mem.read64 (frame s+24) = BitVec.ofNat 64 q.used := a.memory.symm ▸ offsetWord e.valid s f
  have w3 : t.mem.read64 (frame s+32) = BitVec.ofNat 64 q.message.total := a.memory.symm ▸ sizeWord e
  have zero := a.result.trans (success e.valid f)
  simp [State.spAligned,a.stack,address,State.readReg64,RegFile.read] at al g1 g2 g3 w1 w2 w3 zero
  let path : List (Fin 26) := [10,11,12,13,14,15,16,17]
  have loc : Located b t path := by
    simp [path,Located,allowed,scalar,address,r64,State.setPC,State.writeReg64,RegFile.read,RegFile.write,
      State.spAligned,State.readReg64,a.pc,a.live,a.stack,im,al,g1,g2,g3,zero]
  have recd : trace b t path = [(b+40,[])] ++ prepare b s := by
    simp [path,trace,prepare,scalar,address,r64,accesses,instructions,MsPut.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,
      evalAddrMode,a.pc,a.stack,zero]
  refine ⟨roll b t path,recd ▸ loc.run,?_,?_⟩
  case refine_2 => simp [roll,path,scalar,address,r64,State.setPC,State.writeReg64,State.readReg64,RegFile.read,zero,a.memory]
  have red : scalar b t 10 = t.setPC (b+44) := by simp [scalar,address,r64,State.readReg64,RegFile.read,zero]
  simp only [path,roll,fin10,red]
  apply Cursor.mk
  · refine ⟨a.live,a.stack,a.other,?_⟩
    intro i hi h29 h30 h31
    have small (k : BitVec 5) (h : k.toNat < 16) : i ≠ k := by intro eq; subst i; omega
    refine Eq.trans ?_ (a.regs i hi h29 h30 h31)
    simp [roll,path,scalar,address,r64,State.setPC,State.writeReg64,State.readReg64,
      RegFile.read,RegFile.write,h31,small 1#5 (by decide),small 2#5 (by decide),
      small 3#5 (by decide),small 4#5 (by decide),small 5#5 (by decide),zero]
  · simp [roll,path,scalar,address,State.setPC,State.writeReg64]
  · exact h
  all_goals simp [roll,path,scalar,address,r64,State.setPC,State.writeReg64,State.readReg64,
    RegFile.read,RegFile.write,a.stack,zero,success e.valid f,w1,w2,w3,dest]

theorem skip (e : CallBoundary b s q) (a : Resume b s t q) (f : ¬fits q) :
    ∃ u, Segment b t [(b+40,[])] u ∧ Done b s u q := by
  have st : Stable (delta s q) (stage s q) t.mem := a.memory.symm ▸ altered e.valid s
  have im := loaded e (mainStable e.valid st) (fun _ => ordinary e.valid)
  have nz := a.result.trans (full e.valid f)
  have seg : Segment b t [(b+40,[])] (t.setPC (b+96)) := by
    have loc : Located b t [10] := by simp [Located,allowed,a.pc,a.live,address,im]
    have run := loc.run
    simpa [roll,trace,scalar,accesses,instructions,MsPut.ARM64.accesses,r64,nz,a.pc] using run
  refine ⟨_,seg,⟨⟨a.live,a.stack,a.other,a.regs⟩,rfl,?_,a.result⟩⟩
  change t.mem = _
  rw [a.memory,booked,expected,reference,book,rejected e.valid f]

end Libp2p.ConnOut.ARM64
