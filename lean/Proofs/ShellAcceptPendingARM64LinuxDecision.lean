import Proofs.ShellAcceptPendingARM64LinuxReport
namespace Libp2p.ShellAcceptPending.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}


theorem decideReply (e : Boundary b s q) (linked : Linked b s q)
    {j : Nat} (whereTo : reserve q = some j) (d : Reply) (v : State)
    (got : Received b s q (slotPtr s j) d v) : Decision b s q j d v := by
  obtain ⟨unchanged,good,_⟩ := readyFrame e got.stable
  obtain ⟨x,result,xh,xc,xp,xs,xf⟩ :=
    resultStep e good.stable got.atResult got.current got.pointer got.place got.code
  refine ⟨unchanged,x,result,?_⟩
  by_cases test : failed d
  · rw [if_pos test]
    have neg : 2^63 ≤ d.result.toNat := test
    rw [if_pos neg] at xh
    simpa [publish,reference,whereTo,test] using returned e xh good
  rw [if_neg test]
  have accepted : ¬2^63 ≤ d.result.toNat := test
  rw [if_neg accepted] at xh
  obtain ⟨u,call,ip,live,held,stk,back,cur,ptr,sl,fd,mem,sock,level,name,value,size,number⟩ :=
    optionStep e good.stable xh xc xp xs d.result xf
  have workspace : Stable (Temporary s q) v.mem u.mem := by
    rw [mem]
    exact widen (optionWorkspace s q v.mem b) (fun _ hit => .inl hit)
  have stable := thenWrite got.stable workspace
  have safe := thenWrite good.stable (widen workspace (fun _ hit => hit.inside))
  have words := optionWords s q v.mem (resume b)
  refine ⟨u,call,⟨nativeReady e safe ip live stk back,?_,?_,sock,level,name,value,size,number⟩,?_⟩
  · rw [mem]; exact words
  · exact safe.2.1 _ _ (e.scratch 200 (by decide)).1
  intro t reply
  obtain ⟨st,same⟩ := optionEffects e reply stk
  have keep := reply.keep
  have sp : t.sp = frame s := by
    rw [reply.stack,stk]
  apply report e linked whereTo test
    ⟨reply.resume.trans back,reply.live,sp,held.combine keep,rfl⟩ (cur.keep keep)
    ((keep.1 23 (by decide) (by decide)).trans ptr)
    ((keep.1 22 (by decide) (by decide)).trans sl)
    ((keep.1 24 (by decide) (by decide)).trans fd)
    (thenWrite stable st)
  · rw [same.value,mem,(optionSource s q v.mem (resume b)).value,got.source]
  · exact got.limit (by omega)

theorem run (e : Boundary b s q) (linked : Linked b s q) (service : ServiceMap b s q) :
    Executed b s q := by
  obtain ⟨v,path,h⟩ := launch e
  refine ⟨v,path,?_⟩
  cases whereTo : reserve q with
  | none =>
    rw [whereTo] at h
    exact returned e h (localGood spillOk8 (saveOK s))
  | some j =>
    rw [whereTo] at h
    obtain ⟨h,c,ptr,sl⟩ := h
    exact receive e service h c ptr sl (next := Decision b s q j) (decideReply e linked whereTo)

end Libp2p.ShellAcceptPending.ARM64.Linux
