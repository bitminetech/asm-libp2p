import Proofs.ShellInitARM64WindowsLeave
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

def StartupCall (b : Word) (s : State) (m : Memory) (u : State) :=
  u.pc = startBase b ∧ u.status = .Running ∧ u.sp = frame s ∧ Held s u ∧
  u.readReg64 .x0 = context s ∧
  u.readReg64 .lr = b+164 ∧ u.mem = m

theorem ready (e : Boundary b s) (room : Room (context s) (size s) (params s))
    (h : RecordDone b s (cached b s) m v) :
    ∃ u, Single b v (readyTrace b s) u ∧
      StartupCall b s (store m (context s+72) 0) u ∧
      Stable (output s) (cached b s) (store m (context s+72) 0) := by
  obtain ⟨⟨ip,live,stk,held,mem⟩,st,ctx⟩ := h
  have stable := thenWrite (localOnly (cacheOK b s)) (expand st)
  have im := loaded e stable
  have cap := room.space
  have fit : Fits (context s) (size s).toNat (context s+72) 8 := ⟨72,by omega,rfl⟩
  have field := access e stable fit
  have wrote := storeFit (v:=0) st fit
  have final := thenWrite (localOnly (cacheOK b s)) (expand wrote)
  have im2 := loaded e final
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ctx
  simp [word,store] at im2 field wrote
  apply execute (xs:=readyPath)
  simp only [StartupCall]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,entryAt,
    noneSocket,readyPath,readyTrace,ip,live,stk,
    mem,im,im2,ctx,field,wrote,
    tp,vec,startBase,BitVec.sub_eq_add_neg]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j lo hi
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert lo hi;decide
    simp [RegFile.write,g0,g30,reg j lo hi]

theorem fill (e : Boundary b s) (room : Room (context s) (size s) (params s))
    (h : Returned b s v) :
    ∃ u, Single b v (fillTrace b s) u ∧
      StartupCall b s (initialMemory store (params s) (cached b s) (context s)) u ∧
      Stable (output s) (cached b s) (initialMemory store (params s) (cached b s) (context s)) := by
  have stable := localOnly (cacheOK b s)
  obtain ⟨w,rw,first⟩ := beginFill e h room
  obtain ⟨x,rx,slotsDone⟩ := slotLoop e stable room first
  have vals := stableValues e slotsDone.2.1 (values b s room.ok)
  obtain ⟨y,ry,headerDone⟩ := install e stable room vals slotsDone
  obtain ⟨z,rz,last⟩ := recordLoop e stable room headerDone
  obtain ⟨u,ru,final⟩ := ready e room last
  exact ⟨_,singleAppend rw (singleAppend rx (singleAppend ry (singleAppend rz ru))),final⟩

end Libp2p.ShellInit.ARM64.Windows
