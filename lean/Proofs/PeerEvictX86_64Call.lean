import Requirements.PeerEvictX86_64Equal
import Proofs.PeerEvictX86_64Nested

namespace Libp2p.PeerEvict.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights Preserved)
open VarintPut.X86_64 (Observation Region Within)
open ShellAddress.X86_64 (widened)
set_option maxRecDepth 18000
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t : Cpu} {q : Request} {i : Nat}


theorem preserved {u : Cpu} (f : Preserved s t) (g : Preserved t u) : Preserved s u := by
  unfold Preserved at *
  rcases f with ⟨a,b,c,d,e,f,g',h,i,j,k,l⟩
  simpa only [a,b,c,d,e,f,g',h,i,j,k,l] using g

theorem apart (e : Boundary r b s q) {a : Val} (z : changed s q a) : Protected b s a := by
  rcases z with m|⟨j,h,m⟩
  · exact e.separate a m
  apply (e.slotApart j (selected_bound h) a _).1
  apply m.imp _ id
  intro ha
  exact asRegion.mp (SeenFind.subrange 4 (by decide : 4+4 ≤ 184) (asRegion.mpr ha))

structure Resume (b : Val) (s t : Cpu) (q : Request) : Prop extends Fixed s t where
  pc : t.rip = b+105
  memory : t.mem = expected b s q
  output : t.mem.readSize .q s.regs.rcx = result q
  footprint : Footprint s t q
  safe : ∀ o ∈ middle b s q, Within (Readable s q) (changed s q) o
  bound : (middle b s q).length ≤ 6*q.row.count+7

theorem invoke (e : Boundary r b s q) :
    ∃ u v, Segment r b s (before b s q) u ∧ Invoke r b s u v q ∧ Resume b s v q := by
  obtain ⟨t,pre,h⟩ := search e
  cases hit : selected q with
  | none =>
    obtain ⟨u,last,unchanged,pc,mem⟩ := absent e h hit
    refine ⟨u,u,pre.append last,.inl ⟨hit,rfl⟩,unchanged,pc,?_,?_,?_,?_,?_⟩
    · simp [mem,expected,reference,hit]
    · rw [mem,marked,readStored]
    · intro a ha; rw [mem]; exact markStable s q a (fun z => ha (.inl z))
    · simp [middle,hit]
    · simp [middle,hit]
  | some i =>
    obtain ⟨u,last,args⟩ := found e h hit
    obtain ⟨cb,ret⟩ := nested e hit args
    unfold link at ret
    obtain ⟨loc,pc,_,live,sp,ready,mem,tr⟩ := PeerRelease.X86_64.call_execution cb
    have run := loc.firstReturn cb.code pc cb.externalReturn
    have obs : PeerRelease.X86_64.events (b+192) u q.row = middle b s q := by
      simp only [middle,hit,Option.map_some,Option.getD_some,leafTrace,
        PeerRelease.X86_64.events,args.shape,args.row,args.slot,args.stack]
    rw [tr,obs,ret] at run
    have change := ready.outside
    simp only [PeerRelease.X86_64.touched,args.slot,args.row,args.memory] at change
    have stable : Stable (fun p => Region (peer s.regs.rdx i + 4) 4 p ∨
        Region (topicRow s.regs.rsi q i) q.row.span p) (spills b s q)
        (PeerRelease.X86_64.roll u (PeerRelease.X86_64.callSites q.row)).mem := change
    refine ⟨u,_,pre.append last,.inr ⟨i,hit,cb,args.shape,args.row,args.slot,ret,run⟩,
      ⟨live,?_,preserved args.held loc.preserved⟩,pc.trans ret,?_,?_,?_,?_,?_⟩
    · rw [sp,args.stack,frame]
      bv_omega
    · rw [mem,PeerRelease.X86_64.expected,args.memory,args.row,args.slot,expected,reference,hit]
      rfl
    · have extra : Stable (Region (frame s) 16) (marked s q) (spills b s q) := by
        have refl : Stable (Region (frame s) 16) (marked s q) (marked s q) := fun _ _ => rfl
        exact refl.word (fun _ ⟨j,hj,eq⟩ => ⟨j,by omega,eq⟩)
      refine (stable.read ?_).trans ((extra.read ?_).trans (readStored _ _ _))
      · intro p hp z
        apply (e.slotApart i (selected_bound hit) p _).2 (.inr hp)
        apply z.imp _ id
        intro ha
        exact asRegion.mp (SeenFind.subrange 4 (by decide : 4+4 ≤ 184) (asRegion.mpr ha))
      · exact fun p hp stack => e.privateStack p stack hp
    · intro a ha
      exact (change _ fun z => ha (.inr ⟨i,hit,z⟩)).trans
        (spillStable b s q _ fun z => ha (.inl z))
    · have safety : PeerRelease.X86_64.MemoryClaim := PeerRelease.X86_64.equal.memorySafety
      obtain ⟨_,_,_,safe⟩ := safety _ _ _ _ cb
      rw [obs] at safe
      intro o ho
      obtain ⟨rd,wr⟩ := safe o ho
      constructor
      · intro p n eq j hj
        have hz := rd p n eq j hj
        rw [PeerRelease.X86_64.readable,args.shape,args.stack] at hz
        rcases hz with ⟨k,hk,addr⟩ | ⟨k,hk,addr⟩
        · exact .inr (.inr (.inl ⟨k,by omega,addr⟩))
        · exact .inl ⟨k,by omega,addr⟩
      · intro p n eq j hj
        have hz := wr p n eq j hj
        rw [PeerRelease.X86_64.touched,args.row,args.slot] at hz
        exact .inr ⟨i,hit,hz⟩
    · rw [← obs]
      obtain ⟨_,_,bound,_⟩ := PeerRelease.X86_64.call cb
      exact bound

end Libp2p.PeerEvict.X86_64
