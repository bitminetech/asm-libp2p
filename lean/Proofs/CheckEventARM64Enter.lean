import Models.CheckEventARM64Frame
import Proofs.CheckEventARM64View
import Proofs.CheckEventARM64Keys

namespace Libp2p.CheckEvent.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {s t u : State}

@[simp] theorem allow0 (s : State) : allowed s 0 =
    (s.spAligned = true ∧ s.mem.canWrite (s.sp-16) 8 = true ∧ s.mem.canWrite (s.sp-16+8) 8 = true) := by
  simp [show allowed s 0 = (s.spAligned = true ∧ s.mem.canWrite (address (s.sp-16) 0) 8 = true ∧ s.mem.canWrite (address (s.sp-16) 8) 8 = true) from rfl, address]
@[simp] theorem allow1 (s : State) : allowed s 1 = (s.spAligned = true) := rfl
@[simp] theorem observe0 (s : State) : accesses s instructions[0] =
    [.write (s.sp+(-16)) 8,.write (s.sp+(-16)+8) 8] := rfl
@[simp] theorem observe1 (s : State) : accesses s instructions[1] = [] := rfl

def Frame (c : Call) (s t : State) :=
  t.mem.read64 c.frame = s.readReg64 .x29 ∧ t.mem.read64 (c.frame+8) = c.caller ∧
  ambient t = ambient ({s with sp := c.frame} : State) ∧ ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
    t.readReg64 (.gpr j) = s.readReg64 (.gpr j)

theorem enter (e : Boundary c s) :
    ∃ t, Segment c.base s (setupEvents c) t ∧ AtGate c s t t .g0 ∧ Frame c s t := by
  let m := poke (poke s.mem c.frame (s.readReg64 .x29)) (c.frame+8) c.caller
  have f : Same c s m := Same.writeAt e (Same.writeAt e (.refl _ _) (.inl rfl) _) (.inr rfl) _
  have img := loaded e f
  have a := PeerEvict.ARM64.spAlignedOf s (by rw [e.sp];exact e.alignment)
  have align := PeerEvict.ARM64.spAlignedOf ({s with sp := c.frame} : State) e.aligned
  simp [e.sp,State.spAligned,Call.frame,BitVec.sub_eq_add_neg] at align a
  have wr := e.writes c.frame (.inl rfl)
  have wr' := e.writes (c.frame+8) (.inr rfl)
  have link := e.link
  have code := e.code
  simp [r64,address,State.setPC,State.setMem,State.writeReg64,RegFile.write,State.readReg64,RegFile.read,
      Reg.x0,Reg.x1,Reg.x2,Reg.x29,Reg.lr,word,BitVec.add_assoc,peek,poke,imageAt,m,Call.frame,BitVec.sub_eq_add_neg] at img wr wr' link code
  let path : List (Fin 314) := [0,1]
  have run : Located c.base s path ∧ trace c.base s path = setupEvents c := by
    simp [path,trace,Located,setupEvents,r64,address,State.setPC,State.setMem,State.writeReg64,RegFile.write,State.readReg64,RegFile.read,
      Reg.x0,Reg.x1,Reg.x2,Reg.x29,Reg.lr,word,BitVec.add_assoc,peek,poke,imageAt,e.start,e.live,e.sp,State.spAligned,align,e.alignment,a,Call.frame,BitVec.sub_eq_add_neg,wr,wr',link,code,img]
  let t := roll c.base s path
  have seg : Segment c.base s (setupEvents c) t := by
    rw [← run.2]; exact run.1.run
  have mem : t.mem = m := by
    simp [t,roll,path,r64,address,State.setPC,State.setMem,State.writeReg64,RegFile.write,State.readReg64,RegFile.read,
      Reg.x0,Reg.x1,Reg.x2,Reg.x29,Reg.lr,word,BitVec.add_assoc,peek,poke,imageAt,e.sp,Call.frame,BitVec.sub_eq_add_neg,m,link]
  have same : Same c s t.mem := by rw [mem];exact f
  refine ⟨t,seg,⟨⟨?_,?_,⟨rfl,fun _ _ => rfl⟩,rfl,loaded e same,preserve e same,
    fun x hx => same.read _ _ (e.reads x hx),fun x hx => same.read _ _ (e.byteReads x hx),same⟩,?_,?_⟩,?_⟩
  · exact e.live
  · change s.sp-16 = _; rw [e.sp];rfl
  · rfl
  · exact ⟨e.input,e.bound,e.state⟩
  · refine ⟨?_,?_,?_,?_⟩
    · rw [mem];exact (localOther e _ _ _ _ (.inr rfl) (.inl rfl) (by simp)).trans (localRead _ _ _)
    · rw [mem];exact localRead _ _ _
    · simp [t,roll,path,r64,address,State.setPC,State.setMem,State.writeReg64,RegFile.write,State.readReg64,RegFile.read,
      Reg.x0,Reg.x1,Reg.x2,Reg.x29,Reg.lr,word,BitVec.add_assoc,peek,poke,imageAt,ambient,e.sp,Call.frame]
    · intro j _ hj
      have ne : j ≠ 29#5 := by intro eq;subst j;contradiction
      simp [t,roll,path,r64,address,State.setPC,State.setMem,State.writeReg64,RegFile.write,State.readReg64,RegFile.read,
      Reg.x0,Reg.x1,Reg.x2,Reg.x29,Reg.lr,word,BitVec.add_assoc,peek,poke,imageAt,ne]

end Libp2p.CheckEvent.ARM64
