import Proofs.ShellNoConnresetARM64Memory
import Proofs.PeerEvictARM64Memory
import Models.ShellNoConnresetARM64Contract
namespace Libp2p.ShellNoConnreset.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u v : State} {m n : Memory} {prior mode : Bool} {rc err : BitVec 32} {last : Option (BitVec 32)}

def outbound : List (Fin 20) := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]

def Untouched (s t : State) : Prop :=
  (∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 29#5 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
  t.vregs = s.vregs ∧ t.tpidrEl0 = s.tpidrEl0

structure Sent (b : Word) (s u : State) : Prop where
  kept : Untouched s u
  output : u.readReg64 (.gpr 2) = frame s+8
  stack : u.sp = frame s
  memory : u.mem = saved s
  resume : u.readReg64 .lr = b+56

theorem geometry (e : Boundary b s) :
    (frame s).toNat % 16 = 0 := by
  have h := e.stackExtent
  have m := e.stackAlignment
  rw [frame,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];exact h)]
  change (s.sp.toNat - 32) % 16 = 0
  omega

theorem getField (e : Boundary b s) : (saved s).read64 (field s) = initial s :=
  (saveOK s).read64 (fun k hk ha => frameSep e ha ⟨⟨k,hk⟩,rfl⟩)

theorem executable (e : Boundary b s) : (saved s).canExec (api b) 12 = true := by
  have h := (saveOK s).1
  simpa only [Memory.canExec,Memory.allPerm,h] using e.apiCode

theorem send (e : Boundary b s) :
    ∃ u, Segment b s (before b s) u ∧ Ready b u (request (initial s)) ∧ Sent b s u := by
  have g := geometry e
  have al := spAlignedOf s e.stackAlignment
  have sp := spAlignedOf ({s with sp := frame s} : State) g
  have im := loaded e (pairOK s)
  have im' := loaded e (saveOK s)
  have g0 := (e.stack 16 (by decide)).2
  have g1 := (e.stack 24 (by decide)).2
  have g2 := ((pairOK s).2.2.1 _ _).trans (e.stack 0 (by decide)).2
  have g3 := ((pairOK s).2.2.1 _ _).trans (e.stack 8 (by decide)).2
  have g4 := (saveOK s).2.1 _ _ e.fieldR
  have state := getField e
  simp [initial,saved,savedPair,word,frame,field,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1] at al sp im im' g0 g1 g2 g3 g4 state
  let u := roll b s outbound
  have all : Located b s outbound ∧ trace b s outbound = before b s ∧
      u.pc = api b ∧ u.status = .Running ∧
      Untouched s u ∧ u.readReg64 .x0 = initial s ∧ u.readReg64 .x1 = 0x9800000c ∧
      u.readReg64 (.gpr 2) = frame s+8 ∧ u.readReg64 (.gpr 3) = 4 ∧
      u.readReg64 (.gpr 4) = 0 ∧ u.readReg64 (.gpr 5) = 0 ∧
      u.readReg64 (.gpr 6) = frame s+12 ∧ u.readReg64 (.gpr 7) = 0 ∧ u.sp = frame s ∧
      u.mem = saved s ∧ u.readReg64 .lr = b+56 := by
    simp [u,outbound,before,Untouched,initial,saved,savedPair,api,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,word,frame,field,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
      e.code,e.start,e.running,im,im',g0,g1,g2,g3,g4,state,al,sp]
    all_goals
      intro i lo hi h29
      have h0 : i ≠ 0#5 := by intro hz;subst i;revert lo hi; decide
      have h1 : i ≠ 1#5 := by intro hz;subst i;revert lo hi; decide
      have h30 : i ≠ 30#5 := by intro hz;subst i;revert lo hi; decide
      have h2 : i ≠ 2#5 := by intro hz;subst i;revert lo hi; decide
      have h3 : i ≠ 3#5 := by intro hz;subst i;revert lo hi; decide
      have h4 : i ≠ 4#5 := by intro hz;subst i;revert lo hi; decide
      have h5 : i ≠ 5#5 := by intro hz;subst i;revert lo hi; decide
      have h6 : i ≠ 6#5 := by intro hz;subst i;revert lo hi; decide
      have h7 : i ≠ 7#5 := by intro hz;subst i;revert lo hi; decide
      have h9 : i ≠ 9#5 := by intro hz;subst i;revert lo hi; decide
      simp [RegFile.write,h0,h1,h2,h3,h4,h5,h6,h7,h9,h29,h30]
  obtain ⟨loc,tr,pc,run,keep,sock,cmd,ptr,len,x4,x5,x6,x7,stk,mem,link⟩ := all
  refine ⟨u,tr ▸ loc.run,⟨pc,run,?_,?_,sock,cmd,?_,len,⟨x4,x5⟩,?_,x7,?_,?_,?_,?_,?_,link⟩,keep,ptr,stk,mem,link⟩
  · rw [pc,mem];exact executable e
  · rw [stk];exact g

  · rw [ptr,stk]
  · rw [x6,stk]
  · rw [mem,stk];exact (stackValues s).2.2
  · rw [mem,stk]
    simpa [word] using (saveOK s).2.1 _ _ (e.stack 0 (by decide)).1
  · rw [ptr,mem];exact readWordWrite _ _ _
  · rw [ptr,mem];exact (saveOK s).2.1 _ _ (e.stack 8 (by decide)).1
  · rw [ptr,mem];exact ((saveOK s).2.2.1 _ _).trans (e.stack 8 (by decide)).2

end Libp2p.ShellNoConnreset.ARM64
