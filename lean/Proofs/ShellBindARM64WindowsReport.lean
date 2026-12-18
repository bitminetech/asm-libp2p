import Models.ShellBindARM64WindowsDispatch
import Proofs.ShellBindARM64WindowsInvoke
namespace Libp2p.ShellBind.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}


variable {fd err : Word} {d : Response} {old : Memory}

theorem blankSame (p : Prepared s q m) (x : Word) (away : ¬stack s x) (out : ¬extra s q x) :
    m.cells x = (blank s s.mem).cells x := by
  have same : agrees s s.mem (initial s) := by
    have init : Stable (stack s) s.mem (initial s) := spillOk8
    exact init.2.2.2
  have blanked : agrees s (clear6 s s.mem) (clear6 s (initial s)) :=
    same.word.word.word.word.word.word
  exact (p.2.2.2 x (fun hit => hit.elim (fun w => away w.1) out)).trans (blanked x away)

theorem finished (e : Boundary b s q) (p : Prepared s q old)
    (h : StateAt b s 364 m v) (g : Good s q (publish s q d old) m) :
    Finished b s q v d old := by
  obtain ⟨x,step,atLeave,zero⟩ := okStep e g.stable h
  obtain ⟨y,done,abi,value,mem⟩ := leave e atLeave g.stable g.save
  refine ⟨blankSame p,y,singleAppend step done,abi,value.trans zero,?_,?_⟩
  · rw [mem];exact g.same
  · rw [mem];exact g.stable.2.2.2

theorem failWith (e : Boundary b s q) (act : Arrived b s q 360 v) (val : v.readReg64 (.gpr 23) = err)
    (out : publish s q d v.mem = store v.mem (result s) err) :
    Fail b s q d v := by
  obtain ⟨u,path,h,g⟩ := failureStep e (act.prep.current e).1 act.step act.cur val
  exact ⟨u,path,finished e act.prep h (by rw [out];exact g)⟩

theorem cleanup (e : Boundary b s q) (_g : Grants s q)
    (act : Active b s q fd 344 v)
    (cause : Word → Response)
    (post : ∀ err m, publish s q (cause err) m = store m (result s) err) :
    Cleanup b s q fd cause v := by
  unfold Cleanup
  apply invokeLastError e act
  intro t state
  apply invokeCloseSocket e state
  intro y hit value
  exact failWith e hit.toArrived value (post _ _)

theorem record (e : Boundary b s q) (linked : Linked b s q)
    (space : q.count < 4) (act : Active b s q fd 288 v)
    (lim : (sourceValue s v.mem).extent.toNat ≤ 128) : Record b s q fd v := by
  obtain ⟨good,_⟩ := act.prep.current e
  obtain ⟨u,t,path,converted,h,c,tok,_,g⟩ := convert e linked good act.step act.cur act.socket rfl lim
  have unchanged : t.mem.read64 (context s+96) = word q.count := by
    have keep : ∀ a, ¬stack s a → ¬output s q a →
        t.mem.cells a = v.mem.cells a := by
      intro a away free
      apply Eq.trans (g.same a away)
      unfold translated
      cases ShellAddress.reference .windows (sourceValue s v.mem) with
      | none => rfl
      | some x =>
        have st := reflStable (output s q) v.mem
        have st := st.word (p:=result s+word 16) (v:=x.family)
          (fun _ hit => slice (by decide : 16+8 ≤ 48) hit)
        have st := st.word (p:=result s+word 24) (v:=x.port)
          (fun _ hit => slice (by decide : 24+8 ≤ 48) hit)
        have st := st.word (p:=result s+word 32) (v:=x.lowIP)
          (fun _ hit => slice (by decide : 32+8 ≤ 48) hit)
        have st := st.word (p:=result s+word 40) (v:=x.highIP)
          (fun _ hit => slice (by decide : 40+8 ≤ 48) hit)
        simp only [ShellAddress.ARM64.encode,BitVec.add_assoc]
        exact st.2.2.2 a free
    have tmp : Stable (fun a => stack s a ∨ output s q a ∨ extra s q a) s.mem t.mem := by
      refine ⟨g.stable.1,g.stable.2.1,g.stable.2.2.1,?_⟩
      intro x out
      have away : ¬stack s x := fun hit => out (.inl hit)
      have free : ¬output s q x := fun hit => out (.inr (.inl hit))
      refine Eq.trans (keep x away free) ?_
      have hi := blankSame act.prep x away (fun hit => out (.inr (.inr hit)))
      have cleared := reflStable (output s q) s.mem
      have cleared := cleared.word (p:=result s+word 0) (v:=0)
        (fun _ hit => slice (by decide : 0+8 ≤ 48) hit)
      have cleared := cleared.word (p:=result s+word 8) (v:=0)
        (fun _ hit => slice (by decide : 8+8 ≤ 48) hit)
      have cleared := cleared.word (p:=result s+word 16) (v:=0)
        (fun _ hit => slice (by decide : 16+8 ≤ 48) hit)
      have cleared := cleared.word (p:=result s+word 24) (v:=0)
        (fun _ hit => slice (by decide : 24+8 ≤ 48) hit)
      have cleared := cleared.word (p:=result s+word 32) (v:=0)
        (fun _ hit => slice (by decide : 32+8 ≤ 48) hit)
      have cleared := cleared.word (p:=result s+word 40) (v:=0)
        (fun _ hit => slice (by decide : 40+8 ≤ 48) hit)
      apply Eq.trans hi
      exact cleared.2.2.2 x free
    refine Eq.trans (fixed tmp ?_) e.count
    intro x hx inArea
    exact e.distinct x inArea (slice (k:=0) (n:=8) (by decide) (by simpa [word] using hx))
  obtain ⟨y,step,done,ok⟩ := installStep e g unchanged space h c tok
  refine ⟨u,t,y,path,converted,step,finished e act.prep done ?_⟩
  unfold publish
  rw [reference,if_neg (Nat.not_le.mpr space)]
  exact ok

end Libp2p.ShellBind.ARM64.Windows
