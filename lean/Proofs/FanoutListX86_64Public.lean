import Proofs.FanoutListX86_64Bounds

namespace Libp2p.FanoutList.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


variable {b : Args}

theorem observeWalk (h : SamePublic c.a b) (empty : c.a.q.previous = 0)
    (n : Nat) (hn : n ≤ limit c.a.q) :
    walkEvents c n = walkEvents {c with a := b} n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prior := ih (Nat.le_of_succ_le hn)
    have idx := h.permuted_eq empty hn
    have off (j) : c.a.flags j = b.flags j := by
      unfold Args.flags
      rw [h.2.1,h.2.2.2.2.2.2.1]
    have item : c.a.item n = b.item n := by unfold Args.item; rw [h.2.2.2.1]
    have visit : visitEvents c n = visitEvents {c with a := b} n := by
      simp only [visitEvents,item,idx,off]
    unfold walkEvents at *
    rw [List.range_succ,List.flatMap_append,List.flatMap_append,prior]
    simp only [List.flatMap_cons,List.flatMap_nil,visit]

theorem observeLocal (h : SamePublic c.a b) : localEvents c = localEvents {c with a := b} := by
  have prev := h.2.2.2.2.2.2.2.1
  have degree := h.2.2.2.2.2.2.2.2.1
  have poolEq := h.pool_eq
  have size := h.limit_eq
  have transfer := h.2.2.1
  have topic := h.2.2.2.2.1
  unfold localEvents
  by_cases empty : c.a.q.previous = 0
  · have walk := observeWalk h empty _ (Nat.le_refl _)
    simp only [← prev,if_pos empty,leadEvents,chooseEvents,setupEvents,drawEvents,compareEvents,
      lowerEvents,resumeEvents,stopEvents,publishEvents,restoreEvents,Call.frame,
      walk,← size,transfer,topic,poolEq,degree]
  · simp only [← prev,if_neg empty,leadEvents,publishEvents,restoreEvents,Call.frame,transfer,topic]

theorem scanTrace {k : Word} {q l : Candidates.Request} {v : Cpu}
    (h : SamePublic c.a b) (eq : q = l)
    (one : ScanRun rights c k q s t) (two : ScanRun rights {c with a := b} k l u v)
    (a : Placed c s) (d : Placed {c with a := b} u) :
    Candidates.X86_64.events c.candidates s q = Candidates.X86_64.events c.candidates u l := by
  subst l
  obtain ⟨p,j,y,z,sp⟩ := a
  obtain ⟨p',j',y',z',sp'⟩ := d
  obtain ⟨_,_,_,_,_,_,trace⟩ := Candidates.X86_64.publicTrace rights c.candidates s u q one.entry two.entry
    (z.trans (h.2.2.2.1.trans z'.symm)) (y.trans (h.2.2.1.trans y'.symm))
    (p.trans (h.1.trans p'.symm)) (j.trans (h.2.1.trans j'.symm)) (sp.trans sp'.symm)
  exact trace

theorem shuffleTrace {d f : Checkpoints} (h : SamePublic c.a b) (empty : c.a.q.previous = 0)
    (one : DrawRun c d.draw d.drawn)
    (two : DrawRun {c with a := b} f.draw f.drawn) :
    picks c d = picks {c with a := b} f ∧
    Shuffle.SamePlacement (plan c d.draw) (plan c f.draw) ∧
    ∀ j k n, Shuffle.X86_64.touches ((plan c d.draw).plan j k) n =
      Shuffle.X86_64.touches ((plan c f.draw).plan j k) n := by
  have right : (plan c f.draw).count = (pool b.q).length := two.count
  have same : Shuffle.SamePlacement (plan c d.draw) (plan c f.draw) := by
    have seed : (plan c d.draw).drbg = (plan c f.draw).drbg :=
      one.drbg.trans (h.2.2.2.2.2.1.trans two.drbg.symm)
    have stack : d.draw.regs.rsp = f.draw.regs.rsp := one.stack.trans two.stack.symm
    refine ⟨?_,one.range.trans two.range.symm,one.data.trans (h.2.2.2.1.trans two.data.symm),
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
    exact h.2.2.2.2.2.2.2.2.2 empty _ hj
  obtain ⟨order,touches,_⟩ := Shuffle.X86_64.publicTrace.2.2 c.shuffle c.d c.r c.f _ _
    one.entry two.entry same (one.link.trans two.link.symm) reveal
  exact ⟨order,same,touches⟩

theorem publicTrace : PublicTraceClaim := by
  refine ⟨Shuffle.X86_64.publicTrace,?_⟩
  intro rights c a s t same e g
  obtain ⟨d,u,one,_,_,_,nested⟩ := verified e
  obtain ⟨f,v,two,_,_,_,nested'⟩ := verified g
  refine ⟨d,f,u,v,one,two,observeLocal same,?_,?_⟩
  · exact scanTrace same same.final_eq one.2.2.2.1 two.2.2.2.1 nested.1 nested'.1
  · intro empty
    have next : a.q.previous = 0 := same.2.2.2.2.2.2.2.1.symm.trans empty
    have fill := one.2.1
    have fill' := two.2.1
    rw [Fill,if_pos empty] at fill
    rw [Fill,if_pos next] at fill'
    refine ⟨?_,shuffleTrace same empty fill.2.2.2.1 fill'.2.2.2.1⟩
    exact scanTrace same same.2.2.2.2.2.2.1 fill.2.1 fill'.2.1 (nested.2 empty) (nested'.2 next)

end Libp2p.FanoutList.X86_64
