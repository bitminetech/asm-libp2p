import Proofs.ShellAcceptPendingX86_64WindowsReport
namespace Libp2p.ShellAcceptPending.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}


theorem decideReply (e : Boundary r b s q) (linked : Linked r b s q)
    {j : Nat} (whereTo : reserve q = some j) (d : Reply) (v : Cpu)
    (got : Received b s q (slotPtr s j) d v) : Decision r b s q j d v := by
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
  obtain ⟨u,call,ip,live,held,stk,back,cur,ptr,sl,fd,mem,sock,level,name,value⟩ :=
    optionStep e good.stable xh xc xp xs d.result xf
  have workspace : Stable (Temporary s q) v.mem u.mem := by
    rw [mem]
    exact widen (optionWorkspace s q v.mem b) (fun _ hit => .inl hit)
  have stable := thenWrite got.stable workspace
  have safe := thenWrite good.stable (widen workspace (fun _ hit => hit.inside))
  have words := optionWords s q v.mem (resume b)
  refine ⟨u,call,⟨nativeReady e safe ip live stk back,?_,?_,sock,level,name,value,?_,?_⟩,?_⟩
  · rw [mem]; exact words.1
  · exact (e.scratch 200 (by decide)).1

  · rw [stk,show link s+40=frame s+32 by simp [link,BitVec.sub_eq_add_neg,BitVec.add_assoc],mem]
    exact words.2
  · rw [stk,show link s+40=frame s+32 by simp [link,BitVec.sub_eq_add_neg,BitVec.add_assoc]]
    exact (e.scratch 32 (by decide)).1
  intro t reply
  obtain ⟨st,same⟩ := optionEffects e reply stk
  have keep := reply.keep
  have sp : t.regs.rsp = frame s := by
    rw [reply.stack,stk,link,BitVec.sub_add_cancel]
  apply report e linked whereTo test
    ⟨reply.resume.trans back,reply.live,sp,held.combine keep,rfl⟩ (cur.keep keep)
    (keep.2.2.2.2.1.trans ptr)
    (keep.2.2.2.1.trans sl)
    (keep.2.2.2.2.2.1.trans fd)
    (thenWrite stable st)
  · rw [same.value,mem,(optionSource s q v.mem (resume b)).value,got.source]
  · exact got.limit (by omega)

theorem run (e : Boundary r b s q) (linked : Linked r b s q) (service : ServiceMap r b s q) :
    Executed r b s q := by
  obtain ⟨v,path,h⟩ := launch e
  refine ⟨v,path,?_⟩
  cases whereTo : reserve q with
  | none =>
    rw [whereTo] at h
    exact returned e h (localGood spillOk6 (saveOK s))
  | some j =>
    rw [whereTo] at h
    obtain ⟨h,c,ptr,sl⟩ := h
    exact receive e service h c ptr sl (next := Decision r b s q j) (decideReply e linked whereTo)

end Libp2p.ShellAcceptPending.X86_64.Windows
