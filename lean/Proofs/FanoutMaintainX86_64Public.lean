import Proofs.FanoutMaintainX86_64Bounds

namespace Libp2p.FanoutMaintain.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


variable {b : Args}

theorem observeWalk (h : SamePublic c.a b) (empty : (retained c.a.q).length < goal c.a.q)
    (n : Nat) (hn : n ≤ limit c.a.q) :
    walkEvents c n = walkEvents {c with a := b} n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prior := ih (Nat.le_of_succ_le hn)
    have idx := h.permuted_eq empty hn
    have off (j) : c.a.flags j = b.flags j := by
      unfold Args.flags
      rw [h.column,h.initial_eq]
    have item : c.a.item n = b.item n := by unfold Args.item; rw [h.list]
    have visit : visitEvents c n = visitEvents {c with a := b} n := by
      simp only [visitEvents,item,idx,off]
    unfold walkEvents at *
    rw [List.range_succ,List.flatMap_append,List.flatMap_append,prior]
    simp only [List.flatMap_cons,List.flatMap_nil,visit]

theorem observeLocal (h : SamePublic c.a b) : localEvents c = localEvents {c with a := b} := by
  have cnt : c.a.q.count = b.q.count := congrArg Candidates.Request.count h.scan
  have clear : clearEvents c = clearEvents {c with a := b} := by
    funext j
    simp only [clearEvents,Args.flags,h.column,h.initial_eq]
  have keep : keepEvents c = keepEvents {c with a := b} := by
    funext j
    simp only [keepEvents,Args.flags,Args.item,h.column,h.list,h.initial_eq,h.retained_eq]
  have rebuild : rebuildEvents c = rebuildEvents {c with a := b} := by
    simp only [rebuildEvents,clear,keep,cnt,h.retained_eq,resetEvents,clearedEvents,rewindEvents,
      keptEvents,capacityEvents,Call.frame,h.transfer,h.topic]
  have earlier : staleEvents c = staleEvents {c with a := b} := by
    simp only [staleEvents,expireEvents,releaseEvents,Call.frame,h.flags,h.subscribers,h.mesh,
      h.transfer,h.topic]
  unfold localEvents
  by_cases empty : (retained c.a.q).length < goal c.a.q
  · have walk := observeWalk h empty _ (Nat.le_refl _)
    simp only [← h.retained_eq,← h.goal_eq,if_pos empty,leadEvents,chooseEvents,setupEvents,drawEvents,
      compareEvents,lowerEvents,resumeEvents,stopEvents,restoreEvents,Call.frame,walk,← h.limit_eq,
      h.transfer,h.topic,h.pool_eq,h.deficit_eq,rebuild,earlier,h.expired_eq,intakeEvents]
  · simp only [← h.retained_eq,← h.goal_eq,if_neg empty,leadEvents,restoreEvents,Call.frame,
      h.transfer,h.topic,rebuild,earlier,h.expired_eq,intakeEvents]

theorem scanTrace {k : Word} {q l : Candidates.Request} {v : Cpu}
    (h : SamePublic c.a b) (eq : q = l)
    (one : ScanRun rights c k q s t) (two : ScanRun rights {c with a := b} k l u v)
    (a : Placed c s) (d : Placed {c with a := b} u) :
    Candidates.X86_64.events c.candidates s q = Candidates.X86_64.events c.candidates u l := by
  subst l
  obtain ⟨p,j,y,z,sp⟩ := a
  obtain ⟨p',j',y',z',sp'⟩ := d
  obtain ⟨_,_,_,_,_,_,trace⟩ := Candidates.X86_64.publicTrace rights c.candidates s u q one.entry two.entry
    (z.trans (h.list.trans z'.symm)) (y.trans (h.transfer.trans y'.symm))
    (p.trans (h.peers.trans p'.symm)) (j.trans (h.column.trans j'.symm)) (sp.trans sp'.symm)
  exact trace

theorem shuffleTrace {d f : Checkpoints} (h : SamePublic c.a b) (empty : (retained c.a.q).length < goal c.a.q)
    (one : DrawRun c d.draw d.drawn)
    (two : DrawRun {c with a := b} f.draw f.drawn) :
    picks c d = picks {c with a := b} f ∧
    Shuffle.SamePlacement (plan c d.draw) (plan c f.draw) ∧
    ∀ j k n, Shuffle.X86_64.touches ((plan c d.draw).plan j k) n =
      Shuffle.X86_64.touches ((plan c f.draw).plan j k) n := by
  have right : (plan c f.draw).count = (pool b.q).length := two.count
  have same : Shuffle.SamePlacement (plan c d.draw) (plan c f.draw) := by
    have seed : (plan c d.draw).drbg = (plan c f.draw).drbg :=
      one.drbg.trans (h.drbg.trans two.drbg.symm)
    have stack : d.draw.regs.rsp = f.draw.regs.rsp := one.stack.trans two.stack.symm
    refine ⟨?_,one.range.trans two.range.symm,one.data.trans (h.list.trans two.data.symm),
      one.first.trans two.first.symm,one.count.trans ((congrArg List.length h.pool_eq).trans right.symm),
      ?_,?_,seed⟩
    all_goals simp only [plan,Shuffle.X86_64.buffers,Shuffle.Layout.sp,RandomBelow.Layout.pack,stack]
  have reveal : Shuffle.Disclosed (plan c d.draw) (plan c f.draw)
      (byteView d.draw.mem) (byteView f.draw.mem) := by
    intro j hj
    rw [one.count] at hj
    have key : (plan c f.draw).key (byteView f.draw.mem) = b.q.key := two.key
    have counter : (plan c f.draw).counter (byteView f.draw.mem) = b.q.counter := two.counter
    rw [one.count,one.key,one.counter,right,key,counter]
    exact h.order empty _ hj
  obtain ⟨order,touches,_⟩ := Shuffle.X86_64.publicTrace.2.2 c.shuffle c.d c.r c.f _ _
    one.entry two.entry same (one.link.trans two.link.symm) reveal
  exact ⟨order,same,touches⟩

theorem publicTrace : PublicTraceClaim := by
  refine ⟨Shuffle.X86_64.publicTrace,?_⟩
  intro rights c a s t same e g
  obtain ⟨d,u,one,_,_,_,nested⟩ := verified e
  obtain ⟨f,v,two,_,_,_,nested'⟩ := verified g
  refine ⟨d,f,u,v,one,two,observeLocal same,?_,?_⟩
  · intro active
    have other : ¬expired a.q := by rw [← same.expired_eq]; exact active
    have first := one.2.1
    have first' := two.2.1
    rw [Filter,if_neg active] at first
    rw [Filter,if_neg other] at first'
    exact scanTrace same same.scan first.2 first'.2 (nested.1 active) (nested'.1 other)
  · intro empty
    have next : (retained a.q).length < goal a.q := by
      rw [← same.retained_eq,← same.goal_eq]
      exact empty
    have fill := one.2.2.2.1
    have fill' := two.2.2.2.1
    rw [Fill,if_pos empty] at fill
    rw [Fill,if_pos next] at fill'
    refine ⟨?_,shuffleTrace same empty fill.2.2.2.1 fill'.2.2.2.1⟩
    exact scanTrace same same.initial_eq fill.2.1 fill'.2.1 (nested.2 empty) (nested'.2 next)

end Libp2p.FanoutMaintain.X86_64
