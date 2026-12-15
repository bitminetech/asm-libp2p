import Proofs.McFindARM64Memory

namespace Libp2p.McFind.ARM64
open Arm64
open IdxFind (Word Request)
open IdxFind.ARM64 (Contains)
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s : State} {q : Request}

@[local simp] theorem fin0 : (0 : Fin 14).val = 0 := rfl
@[local simp] theorem fin1 : (1 : Fin 14).val = 1 := rfl
@[local simp] theorem fin2 : (2 : Fin 14).val = 2 := rfl
@[local simp] theorem fin3 : (3 : Fin 14).val = 3 := rfl
@[local simp] theorem fin4 : (4 : Fin 14).val = 4 := rfl
@[local simp] theorem fin5 : (5 : Fin 14).val = 5 := rfl
@[local simp] theorem fin6 : (6 : Fin 14).val = 6 := rfl
@[local simp] theorem fin7 : (7 : Fin 14).val = 7 := rfl
@[local simp] theorem fin8 : (8 : Fin 14).val = 8 := rfl
@[local simp] theorem fin9 : (9 : Fin 14).val = 9 := rfl
@[local simp] theorem fin10 : (10 : Fin 14).val = 10 := rfl
@[local simp] theorem fin11 : (11 : Fin 14).val = 11 := rfl
@[local simp] theorem fin12 : (12 : Fin 14).val = 12 := rfl
@[local simp] theorem fin13 : (13 : Fin 14).val = 13 := rfl

def staged (b : Word) (s : State) : State :=
  {s with pc := b-1792, sp := frame s, mem := spills s, regs := (s.regs.write 29 (frame s)).write 30 (b+16)}

theorem frameAlignment (e : CallBoundary b s q) : (frame s).toNat % 16 = 0 := by
  have := e.stackAlignment
  have := e.space
  simp [frame,BitVec.toNat_sub]
  omega

theorem setup (e : CallBoundary b s q) : Segment b s (before b (frame s)) (staged b s) := by
  have code1 := stack_loaded e (half_stable s)
  have code2 := stack_loaded e (saved s)
  have g0 := (e.stack 0 (by decide)).2
  have g1 := (e.stack 1 (by decide)).2
  have g2 := (half_stable s).2.2.1 _ 8 |>.trans ((e.stack 2 (by decide)).2)
  have g3 := (half_stable s).2.2.1 _ 8 |>.trans ((e.stack 3 (by decide)).2)
  have a := spAlignedOf s e.stackAlignment
  have d := spAlignedOf ({s with sp := frame s} : State) (frameAlignment e)
  simp [half,spills,frame,State.spAligned,State.readReg64,Reg.x29,Reg.lr,RegFile.read] at code1 code2 g0 g1 g2 g3 a d
  have loc : Located b s pre := by
    simp [pre,Located,allowed,scalar,address,r64,State.setMem,State.setPC,State.writeReg64,
      State.spAligned,Reg.lr,Reg.x29,State.readReg64,RegFile.read,RegFile.write,
      e.start,e.running,e.code,a,d,code1,code2,g0,g1,g2,g3]
  have seq := loc.run
  have effects : roll b s pre = staged b s := by
    simp [pre,roll,staged,spills,scalar,frame,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,Reg.x29,Reg.lr,RegFile.read,RegFile.write]
  have record : trace b s pre = before b (frame s) := by
    simp [pre,trace,before,scalar,frame,address,accesses,instructions,IdxFind.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,evalAddrMode,e.start,
      BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rwa [effects,record] at seq

theorem nested (e : CallBoundary b s q) : IdxFind.ARM64.CallBoundary (b-1792) (staged b s) q := by
  have h := saved s
  have leaf : IdxFind.ARM64.HasImage (b-1792) (spills s) := by
    apply IdxFind.ARM64.image_transport e.leaf
    intro j
    exact h.2.2.2 _ (fun a => (e.privateStack _ a).2.1 ⟨j,rfl⟩)
  have data := h.data e.valid.index e.data (by
    rintro a (job|query) overlap
    · exact (e.privateStack a overlap).2.2.1 job
    · exact (e.privateStack a overlap).2.2.2.1 query)
  have exec := stack_loaded e h ⟨4,by decide⟩
  have ret : (staged b s).readReg64 .lr = b+16 := rfl
  have top : (b-1792#64).toNat + 144 ≤ 2^64 := by
    have := e.lower
    simp [BitVec.toNat_sub]
    omega
  refine ⟨leaf,top,rfl,e.running,e.valid.index,data,fun j hj => h.2.1 _ _ (e.header j hj),
    fun i => h.2.1 _ _ (e.slot i),fun j hj => h.2.1 _ _ (e.input j hj),?_,
    (h.2.2.1 _ _).trans e.write,e.requestSpan,e.requestAlignment,e.sourceSpan,e.sourceAlignment,
    e.outputSpan,e.outputAlignment,frameAlignment e,?_,?_,exec.2.1,exec.1⟩
  · exact fun i hi => ⟨h.2.1 _ _ (e.row i hi).1,fun j hj => h.2.1 _ _ ((e.row i hi).2 j hj)⟩
  · intro a ha
    obtain ⟨outer,inner,src,state,_⟩ := e.separate a ha
    exact ⟨inner,src,state,fun atRet => outer (subrange 16 (by decide : 16+4 ≤ 56) atRet)⟩
  · intro i hit
    rw [ret] at hit
    have bad : BitVec.ofNat 64 (4*i.val) = 1808 := by bv_omega
    have badNat := congrArg BitVec.toNat bad
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at badNat
    change 4*i.val = 1808 at badNat
    omega

end Libp2p.McFind.ARM64
