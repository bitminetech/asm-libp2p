import Proofs.ShellInitARM64WindowsCommon
namespace Libp2p.ShellInit.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}
open ShellLayout (Params valid rounded stride pollOffset entriesOffset)

theorem stillSaved (e : Boundary b s) (os : Platform b s)
    (room : Room (context s) (size s) (params s)) (call : StartupCall b s m u) (st : Stable (output s) (cached b s) m)
    (change : Stable (ShellWsaStart.ARM64.owned u) u.mem n) : Restorable s n := by
  obtain ⟨_,_,stk,_,ctx,_,mem⟩ := call
  have away (p : Word) (h : body s p) : ¬ShellWsaStart.ARM64.owned u p := by
    rintro (tmp|flag)
    · exact os.independent _ (internal stk tmp) h
    · rw [ShellWsaStart.ARM64.field,ctx] at flag
      have cap := room.space
      exact e.stackFree p (.inl h) (slice (k:=72) (by omega) flag)
  have rd (j : Nat) (hj : j+8 ≤ 80) :
      n.read64 (frame s+word j) = m.read64 (frame s+word j) := by
    rw [← mem]
    exact fixed change (fun p h => away p (slice hj h))
  have a := rd 0 (by decide)
  have b8 := rd 8 (by decide)
  simp [word] at a b8
  simpa [Restorable,a,b8] using restoreStack e st

theorem success (e : Boundary b s) (os : Platform b s)
    (room : Room (context s) (size s) (params s)) (refs : Nat) (x : State)
    (call : StartupCall b s (initialMemory store (params s) (cached b s) (context s)) x)
    (st : Stable (output s) (cached b s) (initialMemory store (params s) (cached b s) (context s))) :
    Startup verified b s x refs := by
  have fresh : (initialMemory store (params s) (cached b s) (context s)).read64 (context s+72) = 0 :=
    by unfold initialMemory store; dsimp only; rw [readWordWrite]
  obtain ⟨entry,stable⟩ := startOK e os room call st fresh
  obtain ⟨u,before,ready,sent⟩ := ShellWsaStart.ARM64.send entry
  have stk := call.2.2.1
  have ctx := call.2.2.2.2.1
  refine ⟨entry,stk,ctx,u,before,ready,fun _ other => ShellWsaStart.ARM64.segment_unique other before rfl,?_⟩
  intro v rc more reply
  obtain ⟨y,tail,⟨kept,back,sp,live⟩,⟨status,flag,count⟩,foot,cost⟩ := ShellWsaStart.ARM64.complete entry sent reply
  have held := call.2.2.2.1
  have change : Stable (ShellWsaStart.ARM64.owned x) x.mem y.mem := by
    obtain ⟨z,run,_,_,mem⟩ := ShellWsaStart.ARM64.receive entry sent reply
    have eq : z = y := cost.2 z run
    rw [← eq,mem]
    exact ShellWsaStart.ARM64.finalFrame sent reply
  have full := thenWrite stable (widen change (fun _ hit => within room call hit))
  have exit : Exit b s y.mem (ShellWsaStart.reference refs rc).status y := by
    refine ⟨⟨back.trans call.2.2.2.2.2.1,live,sp.trans stk,?_,rfl⟩,status⟩
    exact ⟨fun j lo hi => (kept.1 j lo (by omega)).trans (held.1 j lo hi),
      fun j lo hi => (kept.2.1 j lo hi).trans (held.2.1 j lo hi),kept.2.2.trans held.2.2⟩
  obtain ⟨t,last,abi,code,mem⟩ := leave e exit full (stillSaved e os room call st change)
  have good : action (params s) (size s) = .initialize := by
    simp [action,room.ok,Nat.not_lt.mpr room.fits]
  refine ⟨y,tail,cost,t,last,abi,?_,?_,enough b s room (Nat.le_trans cost.1 (by decide)),observable b s⟩
  · intro p far
    rw [mem]
    exact full.2.2.2 p far
  · rw [ShellWsaStart.ARM64.field,ctx] at flag
    simp only [Output,result,good,↓reduceIte]
    refine ⟨code,count,cached b s,(cacheOK b s).2.2.2,by rw [mem];exact flag,?_⟩
    intro p noStack noFlag
    have localOut : ¬ShellWsaStart.ARM64.privateBytes x p :=
      fun hit => noStack (.inr (internal stk hit))
    have flagOut : ¬Contains (ShellWsaStart.ARM64.field x) 8 p := by
      rw [ShellWsaStart.ARM64.field,ctx]; exact noFlag
    rw [mem,foot p localOut (.inr flagOut)]
    rw [call.2.2.2.2.2.2,store]

end Libp2p.ShellInit.ARM64.Windows
