import Proofs.ShellPrepareARM64Option
import Proofs.PeerEvictARM64Memory
import Models.ShellPrepareARM64Contract
namespace Libp2p.ShellPrepare.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u v : State} {m n : Memory} {first : Bool} {rc err : Code} {mode prior : ShellFcntl.Flags} {last : Option Code}


structure Closing (b : Word) (s : State) (rc : Code) (v : State) : Prop where
  pc : v.pc = b+104
  live : v.status = .Running
  stack : v.sp = frame s
  kept : Retained s v
  saved : Saved s v.mem
  value : v.mem.read64 (output s) = rc.setWidth 64

theorem chain {xs ys : List Observation} (m : Single b u xs v) (n : Single b v ys t) :
    Single b u (xs ++ ys) t := by
  have join : Segment b u (xs ++ ys) t := by
    have h := m.1
    clear m
    induction h with
    | stop => exact n.1
    | step i pc live fetch grant tail ih =>
      exact .step i pc live fetch grant (ih n)
  exact ⟨join,fun z g => segment_unique g join rfl⟩

def epilogue : List (Fin 30) := [26,27,28,29]

theorem close (e : Boundary b s) (h : Closing b s rc v) :
    ∃ t, Single b v (exitTrace b s) t ∧ Preserved s t ∧ t.readReg64 .x0 = 0 ∧ t.mem = v.mem := by
  have keep := h.kept.1
  have vec := h.kept.2.1
  have tls := h.kept.2.2
  simp [State.readReg64,RegFile.read,State.readVReg128] at keep vec
  have im := loaded e h.saved.1
  have pc := h.pc
  have stack := h.stack
  have frameOk := e.stackExtent
  have aligned := e.stackAlignment
  have m : (s.sp-16).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 16 ≤ _;omega)]
    change (s.sp.toNat-16)%16 = 0
    omega
  have al := spAlignedOf ({s with sp := s.sp-16} : State) m
  have r0 := h.saved.1.2.1 _ _ (e.stack 16 (by decide)).1
  have r1 := h.saved.1.2.1 _ _ (e.stack 24 (by decide)).1
  have fp := h.saved.2.2.2.1
  have lr := h.saved.2.2.2.2
  simp [word,frame,requestPtr,output,resume,child,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1] at pc stack al r0 r1 fp lr
  apply execute (xs:=epilogue)
  simp [epilogue,exitTrace,Preserved,Kept,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,word,frame,requestPtr,output,resume,child,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
    pc,stack,im,r0,r1,fp,lr,al,tls,h.live]
  refine ⟨?_,vec⟩
  intro i lo hi
  by_cases h29 : i = 29#5
  · subst i; simp
  have lt : i.toNat ≤ 28 := by
    have ne : i.toNat ≠ 29 := by
      intro eq
      exact h29 (BitVec.eq_of_toNat_eq eq)
    omega
  have h30 : i ≠ 30#5 := by intro hz;subst i;revert hi;decide
  have h0 : i ≠ 0#5 := by intro hz;subst i;revert lo;decide
  simp [RegFile.write,h29,h30,h0,keep i lo lt]

theorem done {xs : List Observation} {ans : Result} (e : Boundary b s)
    (seg : Single b u xs v) (h : Closing b s rc v) (ha : ans.value = rc.setWidth 64) :
    ∃ t, Single b u (xs ++ exitTrace b s) t ∧ Preserved s t ∧ Output s t ans ∧ Footprint s t := by
  obtain ⟨t,g,abi,status,mem⟩ := close e h
  refine ⟨t,chain seg g,abi,⟨status,?_⟩,?_⟩
  · rw [mem,h.value,ha]
  · unfold Footprint
    rw [mem]
    exact h.saved.1.2.2.2

end Libp2p.ShellPrepare.ARM64
