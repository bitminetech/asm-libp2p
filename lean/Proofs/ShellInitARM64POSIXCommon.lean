import Requirements.ShellInitARM64POSIXEqual
import Proofs.ShellInitARM64POSIXFill
namespace Libp2p.ShellInit.ARM64.POSIX
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}
open ShellLayout (Params valid rounded stride pollOffset entriesOffset)

def verified (b : Word) (s t : State) (refs more : Nat) (rc : Option (BitVec 32)) (n : Nat) :=
  Preserved s t ∧ Footprint s t ∧ Output s t refs more rc ∧ n ≤ 393420 ∧ Public b s

theorem observable (b : Word) (s : State) : Public b s := by
  intro y sp arg ctx param len
  simp only [enterTrace,layoutTrace,rejectTrace,smallTrace,fillTrace,leaveTrace,
    beginFillTrace,fixedTrace,readyTrace,layout,frame,sp,arg,ctx,param,len,and_self]

theorem layoutCost (b : Word) (s : State) : (layoutTrace b s).length ≤ 28 := by
  unfold layoutTrace
  rw [List.length_map]
  unfold ShellLayout.ARM64.path
  split <;> (try split) <;> (try split) <;> (try split)
  all_goals decide

theorem enough (b : Word) (s : State) (room : Room (context s) (size s) (params s))
    {n : Nat} (bounded : n ≤ 19) : cost b s (fillTrace b s) n ≤ 393420 := by
  have slots := events_length (observe:=slotTrace b) (k:=4) (fun _ => rfl) 8 28 (context s+40)
  have records := events_length (observe:=recordTrace b) (k:=6) (fun _ => rfl)
    (stride (params s)) (params s).capacity.toNat (context s+entriesOffset (params s))
  simp only [cost,fillTrace,List.length_append,slots,records,enterTrace,beginFillTrace,
    fixedTrace,readyTrace,leaveTrace,List.length_cons,List.length_nil]
  have layoutLimit := layoutCost b s
  have cap := room.ok.2.1
  omega

theorem failed (e : Boundary b s) {x : State} (refs : Nat) {mid : List Observation} {status : Word}
    (short : mid.length ≤ 8)
    (h : Exit b s (cached b s) status x)
    (error : action (params s) (size s) ≠ .initialize)
    (out : result (params s) (size s) refs none = ⟨status,0,refs⟩) :
    Finish verified b s x refs refs none (cost b s mid 0) := by
  have safe := cacheOK b s
  have full := localOnly safe
  obtain ⟨t,run,abi,rc,mem⟩ := leave e h full (recover b s).2
  refine ⟨_,run,abi,?_,?_,?_,observable b s⟩
  · intro p far
    rw [mem]
    exact full.2.2.2 p far
  · unfold Output
    rw [out]
    refine ⟨rc,rfl,?_⟩
    rw [if_neg error,mem]
    exact safe.2.2.2
  · have limit := layoutCost b s
    simp only [cost,enterTrace,leaveTrace,List.length_cons,List.length_nil]
    omega

theorem firstPart (e : Boundary b s) (sent : Sent b s u) :
    ShellLayout.ARM64.callTrace (layoutBase b) u = layoutTrace b s := by
  have eq := (callOK e sent).2
  obtain ⟨_,_,stk,_,arg,buf,_⟩ := sent
  simp [ShellLayout.ARM64.callTrace,layoutTrace,eq,arg,buf]

theorem success (e : Boundary b s) (room : Room (context s) (size s) (params s)) (refs : Nat)
    (x : State) (h : Exit b s (initialMemory store (params s) (cached b s) (context s)) 0 x)
    (st : Stable (output s) (cached b s) (initialMemory store (params s) (cached b s) (context s))) :
    Finish verified b s x refs refs none (cost b s (fillTrace b s) 0) := by
  have safe := cacheOK b s
  have full := thenWrite (localOnly safe) (expand st)
  obtain ⟨t,run,abi,rc,mem⟩ := leave e h full (restoreStack e st)
  refine ⟨_,run,abi,?_,?_,enough b s room (by decide),observable b s⟩
  · intro p far
    rw [mem]
    exact full.2.2.2 p far
  · have good : action (params s) (size s) = .initialize := by
      simp [action,room.ok,Nat.not_lt.mpr room.fits]
    simp only [Output,result,good,↓reduceIte]
    exact ⟨rc,trivial,_,safe.2.2.2,mem⟩

end Libp2p.ShellInit.ARM64.POSIX
