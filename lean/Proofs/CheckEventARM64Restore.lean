import Proofs.CheckEventARM64Ready
import Requirements.CheckEventARM64ABI

namespace Libp2p.CheckEvent.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {s t u : State}

variable {x : State} {v : Word}


@[simp] theorem allow312 (s : State) : allowed s 312 =
    (s.spAligned = true ∧ s.mem.canRead s.sp 8 = true ∧ s.mem.canRead (s.sp+8) 8 = true) := by
  simp [show allowed s 312 = (s.spAligned = true ∧ s.mem.canRead (address s.sp 0) 8 = true ∧ s.mem.canRead (address s.sp 8) 8 = true) from rfl,address]
@[simp] theorem allow313 (s : State) : allowed s 313 = True := rfl
@[simp] theorem observe312 (s : State) : accesses s instructions[312] =
    [.read s.sp 8,.read (s.sp+8) 8] := rfl
@[simp] theorem observe313 (s : State) : accesses s instructions[313] = [] := rfl

theorem restore (e : Boundary c s) (fr : Frame c s x) (h : Ready c s x t v) :
    ∃ u, Segment c.base t (cleanupEvents c) u ∧ ABI c s u ∧ u.readReg64 .x0 = v ∧ Same c s u.mem := by
  obtain ⟨pc,live,sp,res,same,mem,amb,keep⟩ := h
  obtain ⟨fp,lr,ambientEq,regs⟩ := fr
  rw [← mem] at fp lr
  have img := loaded e same
  have rd := same.read _ _ (e.reads c.frame (.inl (.inl rfl)))
  have rd' := same.read _ _ (e.reads (c.frame+8) (.inl (.inr rfl)))
  have alg := PeerEvict.ARM64.spAlignedOf t (by rw [sp];exact e.aligned)
  simp at rd'
  have back : c.frame+16#64 = c.stack := BitVec.sub_add_cancel _ _
  let path : List (Fin 314) := [312,313]
  have run : Located c.base t path ∧ trace c.base t path = cleanupEvents c := by
    simp [path,trace,Located,cleanupEvents,r64,address,State.setPC,State.setMem,State.writeReg64,RegFile.write,State.readReg64,RegFile.read,
      Reg.x0,Reg.x1,Reg.x2,Reg.x29,Reg.lr,word,BitVec.add_assoc,peek,poke,imageAt,pc,live,sp,alg,img,rd,rd',Call.resume]
  let u := roll c.base t path
  have seg : Segment c.base t (cleanupEvents c) u := by
    rw [← run.2];exact run.1.run
  refine ⟨u,seg,⟨?_,?_,live,?_,?_,?_,?_⟩,res,same⟩
  · change t.mem.read64 (address t.sp 8) = _
    rw [sp];exact lr.trans e.link.symm
  · change address t.sp 16 = _
    rw [sp];exact back.trans e.sp.symm
  · change t.mem.read64 (address t.sp 8) = _
    rw [sp];exact lr.trans e.link.symm
  · change t.mem.read64 t.sp = _
    rw [sp]; exact fp
  · have q := congrArg (fun y : State => {y with sp := s.sp}) (amb.trans ambientEq)
    simpa [u,path,roll,r64,address,State.setPC,State.setMem,State.writeReg64,RegFile.write,State.readReg64,RegFile.read,
      Reg.x0,Reg.x1,Reg.x2,Reg.x29,Reg.lr,word,BitVec.add_assoc,peek,poke,imageAt,ambient,sp,back,e.sp] using q
  · intro j hj hi
    have ne : j ≠ 29#5 := by intro eq;subst j;contradiction
    have nl : j ≠ 30#5 := by intro eq;subst j;contradiction
    simpa [u,path,roll,r64,address,State.setPC,State.setMem,State.writeReg64,RegFile.write,State.readReg64,RegFile.read,
      Reg.x0,Reg.x1,Reg.x2,Reg.x29,Reg.lr,word,BitVec.add_assoc,peek,poke,imageAt,ne,nl] using (keep j hj hi).trans (regs j hj hi)

end Libp2p.CheckEvent.ARM64
