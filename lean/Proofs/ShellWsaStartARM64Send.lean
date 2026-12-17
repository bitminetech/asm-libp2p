import Proofs.ShellWsaStartARM64Memory
import Proofs.PeerEvictARM64Memory
import Models.ShellWsaStartARM64Contract
namespace Libp2p.ShellWsaStart.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u v : State} {m n : Memory} {refs more : Nat} {rc : BitVec 32}

def outbound : List (Fin 18) := [0,1,2,3,4,5,6,7]

def Untouched (s t : State) : Prop :=
  (∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 19#5 → i ≠ 29#5 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
  t.vregs = s.vregs ∧ t.tpidrEl0 = s.tpidrEl0

structure Sent (b : Word) (s u : State) : Prop where
  kept : Untouched s u
  context : u.readReg64 (.gpr 19) = s.readReg64 .x0
  stack : u.sp = data s
  output : u.readReg64 .x1 = data s
  memory : u.mem = saved s
  resume : u.readReg64 .lr = b+32

theorem geometry (e : Boundary b s) :
    (frame s).toNat % 16 = 0 ∧ (data s).toNat % 16 = 0 ∧ (data s).toNat + 408 ≤ 2^64 := by
  have h := e.stackExtent
  have m := e.stackAlignment
  have z := s.sp.isLt
  have eq : data s = s.sp - 448 := by simp [data,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rw [eq,frame,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 32 ≤ _;omega),
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def];exact h)]
  change (s.sp.toNat - 32) % 16 = 0 ∧ (s.sp.toNat - 448) % 16 = 0 ∧ s.sp.toNat - 448 + 408 ≤ 2^64
  omega

theorem executable (e : Boundary b s) : (saved s).canExec (api b) 12 = true := by
  have h := (saveOK s).1
  simpa only [Memory.canExec,Memory.allPerm,h] using e.apiCode

theorem send (e : Boundary b s) :
    ∃ u, Segment b s (before b s) u ∧ Ready b u (request (data s)) ∧ Sent b s u := by
  have g := geometry e
  have al := spAlignedOf s e.stackAlignment
  have sp := spAlignedOf ({s with sp := frame s} : State) g.1
  have im := loaded e (widen (pairOK s) (fun _ h => .inl h))
  have im' := loaded e (widen (saveOK s) (fun _ h => .inl h))
  have g0 := (e.stack 0 (by decide)).2
  have g1 := (e.stack 8 (by decide)).2
  have g2 := ((pairOK s).2.2.1 _ _).trans (e.stack 16 (by decide)).2
  have g3 := ((pairOK s).2.2.1 _ _).trans (e.stack 24 (by decide)).2
  simp [saved,savedPair,word,frame,data,field,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1] at al sp im im' g0 g1 g2 g3
  let u := roll b s outbound
  have all : Located b s outbound ∧ trace b s outbound = before b s ∧
      u.pc = api b ∧ u.status = .Running ∧ (u.readReg64 .x0).setWidth 16 = 514 ∧
      Untouched s u ∧ u.readReg64 (.gpr 19) = s.readReg64 .x0 ∧ u.sp = data s ∧
      u.readReg64 .x1 = data s ∧ u.mem = saved s ∧ u.readReg64 .lr = b+32 := by
    simp [u,outbound,before,Untouched,saved,savedPair,api,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,word,frame,data,field,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
      e.code,e.start,e.running,im,im',g0,g1,g2,g3,al,sp]
    all_goals
      intro i lo hi h19 h29
      have h0 : i ≠ 0#5 := by intro hz;subst i;revert lo hi; decide
      have h1 : i ≠ 1#5 := by intro hz;subst i;revert lo hi; decide
      have h30 : i ≠ 30#5 := by intro hz;subst i;revert lo hi; decide
      simp [RegFile.write,h0,h1,h19,h29,h30]
  obtain ⟨loc,tr,pc,run,ver,keep,ptr,stk,arg,mem,link⟩ := all
  refine ⟨u,tr ▸ loc.run,⟨pc,run,?_,ver,arg,?_,?_,stk.symm,rfl,?_,link⟩,keep,ptr,stk,arg,mem,link⟩
  · rw [pc,mem];exact executable e
  · rw [stk];exact g.2.1
  · rw [stk];exact g.2.2
  · rw [mem];exact ((saveOK s).2.2.1 _ _).trans e.output

end Libp2p.ShellWsaStart.ARM64
