import Proofs.ShellInitARM64WindowsLoops
namespace Libp2p.ShellInit.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}
open ShellLayout (Params valid rounded stride pollOffset entriesOffset)

def saved (s : State) :=
  (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)

def initial (s : State) := (saved s).write64 (frame s+16) (context s)

theorem pairOK (s : State) : Stable (body s) s.mem (saved s) := by
  have h := Stable.refl (body s) s.mem
  refine (h.word (p:=frame s) (v:=s.readReg64 .x29) ?_).word ?_
  · exact fun _ a => (subrange (n:=8) 0 (by decide) (by simpa using a))
  · exact fun _ a => (subrange 8 (by decide) a)

theorem initOK (s : State) : Stable (body s) s.mem (initial s) :=
  (pairOK s).word (fun _ hit => slice (k:=16) (by decide) hit)

def Sent (b : Word) (s u : State) :=
  u.pc = layoutBase b ∧ u.status = .Running ∧ u.sp = frame s ∧ Held s u ∧
  u.readReg64 .x0 = input s ∧ u.readReg64 .x1 = layout s ∧
  u.readReg64 .lr = resume b ∧ u.mem = initial s

theorem enter (e : Boundary b s) :
    ∃ u, Single b s (enterTrace b s) u ∧ Sent b s u := by
  have al := PeerEvict.ARM64.spAlignedOf s e.stackAlignment
  have fa := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) e.leafStackAligned
  have im1 := loaded e (localOnly (pairOK s))
  have im2 := loaded e (localOnly (initOK s))
  have w0 := (e.scratch 0 (by decide)).2
  have w8 := (e.scratch 8 (by decide)).2
  have w16 := (pairOK s).2.2.1 (frame s+16) 8
  rw [(show s.mem.canWrite (frame s+16) 8 = true from (e.scratch 16 (by decide)).2)] at w16
  simp [frame,word,initial,saved,context,State.spAligned,Reg.x1,Reg.x29,Reg.lr,State.readReg64,
    RegFile.read,BitVec.sub_eq_add_neg,BitVec.add_assoc] at al fa im1 im2 w0 w8 w16
  apply execute (xs:=enterPath)
  simp only [Sent]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,entryAt,
    noneSocket,enterPath,enterTrace,layoutBase,resume,layout,
    input,context,frame,initial,saved,BitVec.sub_eq_add_neg,
    e.start,e.running,e.code,al,fa,im1,
    im2,w0,w8,w16]
  all_goals
    intro j lo hi
    have g1 : j ≠ 1#5 := by intro hz;subst j;revert lo hi;decide
    have g29 : j ≠ 29#5 := by intro hz;subst j;revert lo hi;decide
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert lo hi;decide
    simp [RegFile.write,g1,g29,g30]

end Libp2p.ShellInit.ARM64.Windows
