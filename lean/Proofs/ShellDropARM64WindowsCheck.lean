import Models.ShellDropARM64WindowsTrace
import Proofs.ShellDropARM64WindowsMemory
namespace Libp2p.ShellDrop.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory} {l : Lease} {q : Request}
open ShellConnEvent

theorem execute {xs : List (Fin 32)} {es : List Observation} {post : State → Prop}
    (h : Located b v xs ∧ trace b v xs = es ∧ post (roll b v xs)) :
    ∃ u, Single b v es u ∧ post u := by
  obtain ⟨l,tr,o⟩ := h
  subst es
  exact ⟨_,⟨l.run,fun _ g => segment_unique g l.run rfl⟩,o⟩


def Checked (b : Word) (s : State) (q : Request) (v : State) : Prop :=
  v.pc = (if Fits q then b+40 else b+116) ∧ v.status = .Running ∧ Retained s v ∧ v.sp = frame s ∧
  v.mem = saved s ∧ v.readReg64 .x0 = entry s ∧ v.readReg64 .x1 = events s ∧
  v.readReg64 (.gpr 2) = errorPtr s ∧ v.readReg64 (.gpr 4) = word q.cursor ∧
  v.readReg64 (.gpr 5) = word q.count ∧ v.readReg64 (.gpr 6) = 32

theorem check (e : Boundary b s l q) :
    ∃ v, Single b s (checkTrace b s) v ∧ Checked b s q v := by
  obtain ⟨r0,v0⟩ := borrowed e .extent
  obtain ⟨r1,v1⟩ := borrowed e .offset
  obtain ⟨r2,v2⟩ := borrowed e .count
  have al := PeerEvict.ARM64.spAlignedOf s e.stackAlignment
  have im := loaded e (initialOK s q)
  have w0 := (e.stack 0 (by decide)).2
  have w8 := (e.stack 8 (by decide)).2
  have carry : (VarintLength.ARM64.compareFlags (BitVec.ofNat 64 q.room) 32).c = decide (Fits q) := by
    rw [VarintLength.ARM64.compare_carry]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact room_test e.valid)
  simp only [show (32 : BitVec 64) = 32#64 from rfl] at carry
  simp [entry,events,errorPtr,frame,api,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved] at r0 r1 r2 v0 v1 v2 al im w0 w8
  apply execute (xs:=checkPath)
  simp [Checked,checkPath,checkTrace,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,entry,events,errorPtr,frame,api,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved,
    e.start,e.running,r0,r1,r2,v0,v1,v2,al,im,w0,w8,carry,e.code,cursor_eq,room_eq e.valid]
  intro j lo hi
  have g3 : j ≠ 3#5 := by intro hz;subst j;revert lo hi;decide
  have g4 : j ≠ 4#5 := by intro hz;subst j;revert lo hi;decide
  have g5 : j ≠ 5#5 := by intro hz;subst j;revert lo hi;decide
  have g6 : j ≠ 6#5 := by intro hz;subst j;revert lo hi;decide
  have g29 : j ≠ 29#5 := by intro hz;subst j;revert lo hi;decide
  have g30 : j ≠ 30#5 := by intro hz;subst j;revert lo hi;decide
  simp [RegFile.write,g3,g4,g5,g6,g29,g30]

end Libp2p.ShellDrop.ARM64.Windows
