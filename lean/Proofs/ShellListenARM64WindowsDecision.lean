import Proofs.ShellListenARM64WindowsReport
namespace Libp2p.ShellListen.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}


variable {fd : Word} {j : Nat}

theorem arrived (h : StateAt b s j m v) (c : cursor s q v) (p : Prepared s q m) :
    Arrived b s q j v := by
  have eq := h.2.2.2.2
  subst m
  exact ⟨h,c,p⟩

theorem active (h : StateAt b s j m v) (c : cursor s q v) (p : Prepared s q m) (tok : v.readReg64 (.gpr 24) = fd) :
    Active b s q fd j v := ⟨arrived h c p,tok⟩


theorem readName (e : Boundary b s q) (g : Grants s q) (linked : Linked b s q)
    (space : q.count < 4) (act : Active b s q fd 244 v) :
    ReadName b s q fd v := by
  apply invokeLocalName e g act
  intro y state bounded
  obtain ⟨x,step,atNext,cur,sock,_⟩ :=
    localNameTestStep e (state.prep.safe e) state.step state.cur state.socket rfl
  refine ⟨x,step,?_⟩
  by_cases bad : rejected (y.readReg64 .x0)
  · rw [if_pos bad]
    unfold rejected at bad
    rw [if_pos bad] at atNext
    apply cleanup e g (active atNext cur state.prep sock)
    intro err m
    unfold publish
    rw [reference,if_neg (Nat.not_le.mpr space)]
    rfl
  · rw [if_neg bad]
    have small := bounded bad
    unfold rejected at bad
    rw [if_neg bad] at atNext
    apply record e linked space (active atNext cur state.prep sock)
    rw [atNext.2.2.2.2];exact small

theorem listen (e : Boundary b s q) (g : Grants s q) (linked : Linked b s q)
    (space : q.count < 4) (act : Active b s q fd 224 v) :
    Listen b s q fd v := by
  apply invokeListenSocket e act
  intro y state
  obtain ⟨x,step,atNext,cur,sock,_⟩ :=
    listenSocketTestStep e (state.prep.safe e) state.step state.cur state.socket rfl
  refine ⟨x,step,?_⟩
  by_cases bad : rejected (y.readReg64 .x0)
  · rw [if_pos bad]
    unfold rejected at bad
    rw [if_pos bad] at atNext
    apply cleanup e g (active atNext cur state.prep sock)
    intro err m
    unfold publish
    rw [reference,if_neg (Nat.not_le.mpr space)]
    rfl
  · rw [if_neg bad]

    unfold rejected at bad
    rw [if_neg bad] at atNext
    exact readName e g linked space (active atNext cur state.prep sock)

theorem bind (e : Boundary b s q) (g : Grants s q) (linked : Linked b s q)
    (space : q.count < 4) (act : Active b s q fd 184 v) :
    Bind b s q fd v := by
  obtain ⟨u,t,path,encoded,h,c,tok,len,change⟩ :=
    encode e linked (act.prep.safe e) act.step act.cur act.socket
  refine ⟨u,t,path,encoded,?_⟩
  apply invokeBindSocket e g (active h c (act.prep.localWork change) tok) len
  intro y state
  obtain ⟨x,step,atNext,cur,sock,_⟩ :=
    bindSocketTestStep e (state.prep.safe e) state.step state.cur state.socket rfl
  refine ⟨x,step,?_⟩
  by_cases bad : rejected (y.readReg64 .x0)
  · rw [if_pos bad]
    unfold rejected at bad
    rw [if_pos bad] at atNext
    apply cleanup e g (active atNext cur state.prep sock)
    intro err m
    unfold publish
    rw [reference,if_neg (Nat.not_le.mpr space)]
    rfl
  · rw [if_neg bad]

    unfold rejected at bad
    rw [if_neg bad] at atNext
    exact listen e g linked space (active atNext cur state.prep sock)

theorem configure (e : Boundary b s q) (g : Grants s q) (linked : Linked b s q)
    (space : q.count < 4) (act : Arrived b s q 108 v)
    (domain : v.readReg64 (.gpr 22) = family .windows q) (value : v.readReg64 .x0 = fd) :
    Configure b s q fd v := by
  have safe := act.prep.safe e
  obtain ⟨u,keep,h,c,tok,dom⟩ := keepSocketStep e safe act.step act.cur fd value domain
  refine ⟨u,keep,?_⟩
  apply invokeListenOpt e (active h c act.prep tok) dom
  intro y now familyEq
  obtain ⟨x,test,hx,cx,tx⟩ := v6TestStep e (now.prep.safe e) now.step now.cur fd now.socket familyEq
  refine ⟨x,test,?_⟩
  by_cases is6 : q.address.family = 6
  · rw [if_pos is6] at hx ⊢
    apply invokeV6 e (active hx cx now.prep tx)
    intro t state
    exact bind e g linked space state
  · rw [if_neg is6] at hx ⊢
    exact bind e g linked space (active hx cx now.prep tx)

theorem decideReply (e : Boundary b s q) (g : Grants s q) (linked : Linked b s q)
    (space : q.count < 4) (act : Arrived b s q 96 v)
    (domain : v.readReg64 (.gpr 22) = family .windows q)
    (value : v.mem.read64 (frame s+96) = fd) :
    Decision b s q fd v := by
  have safe := act.prep.safe e
  obtain ⟨x,path,h,c,dom,val⟩ := openedStep e safe act.step act.cur domain value
  refine ⟨x,path,?_⟩
  by_cases bad : 2^63 ≤ fd.toNat
  · rw [if_pos bad] at h ⊢
    obtain ⟨t,step,ht,ct,neg⟩ := openFailedStep e safe h c val
    refine ⟨t,step,failWith e (arrived ht ct act.prep) neg ?_⟩
    unfold publish
    rw [reference,if_neg (Nat.not_le.mpr space)]
    rfl
  · rw [if_neg bad] at h ⊢
    exact configure e g linked space (arrived h c act.prep) dom val

end Libp2p.ShellListen.ARM64.Windows
