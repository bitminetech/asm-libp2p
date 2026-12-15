import Proofs.PeerEvictARM64Dispatch

namespace Libp2p.PeerEvict.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient compareFlags compare_carry)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t : State} {q : Request} {i : Nat}

open SeenFind (subrange)

theorem selected_bound (hit : selected q = some i) : i < q.count := by
  have opt := optimal q 0
  rw [← show selected q = winner q 0 from rfl,hit,Best] at opt
  exact opt.2.1

theorem nested (e : CallBoundary b s q) (hit : selected q = some i) (a : Args b s t q i) :
    PeerRelease.ARM64.CallBoundary (b+208) t q.row := by
  have hi := selected_bound hit
  have h : Stable (localBytes s) s.mem t.mem := a.memory.symm ▸ markStable s q
  have im : PeerRelease.ARM64.HasImage (b+208) t.mem := by
    apply PeerRelease.ARM64.image_transport e.leaf
    intro j
    exact h.2.2.2 _ (fun ha => (e.separate _ ha).2.1 ⟨j,rfl⟩)
  have resume := loaded e h ⟨26,by decide⟩
  have upper : (b+208#64).toNat + 44 ≤ 2^64 := by
    have := e.codeExtent
    simp [BitVec.toNat_add]
    omega
  obtain ⟨ps,pa,pw⟩ := e.peerSpan i hi
  obtain ⟨rs,ra,rw⟩ := e.rowSpan i hi
  have rc := (stableHeader e h).1
  have read := h.2.1 _ _ (e.header 0 (by decide))
  simp at read
  refine ⟨im,upper,a.pc,a.live,e.valid.1,by rw [a.shape]; exact rc,
    by rw [a.shape]; exact read,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [a.slot,h.2.2.1]; exact pw
  · intro j hj; rw [a.row,h.2.2.1]; exact rw j hj
  · rw [a.shape]; have := e.requestSpan; omega
  · rw [a.shape]; exact e.requestAlignment
  · rw [a.row]; exact rs
  · rw [a.row]; exact ra
  · rw [a.slot]; exact ps
  · rw [a.slot]; exact pa
  · rw [a.stack]; exact frameAlignment e
  · rw [a.slot,a.row]; exact e.distinct i hi i hi
  · intro p hp
    rw [PeerRelease.ARM64.owned,a.slot,a.row] at hp
    have z := (e.slotApart i hi p hp).1
    rw [a.shape,a.ret]
    exact ⟨z.2.1,fun ⟨j,hj⟩ => z.2.2.1 ⟨⟨j.val,by omega⟩,hj⟩,
      fun hr => z.1 (subrange 104 (by decide : 104+4 ≤ 116) hr)⟩
  · intro j bad
    rw [a.ret] at bad
    have wrong : BitVec.ofNat 64 (4*j.val) = -104#64 := by bv_omega
    have den := congrArg BitVec.toNat wrong
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at den
    change 4*j.val = 18446744073709551512 at den
    omega
  · rw [a.ret]; exact resume.2.1
  · rw [a.ret]; exact resume.1

structure Resume (b : Word) (s t : State) (q : Request) : Prop extends Fixed s t where
  pc : t.pc = b+104
  memory : t.mem = expected s q

theorem invoke (e : CallBoundary b s q) :
    ∃ u v, Segment b s (before b s q) u ∧ Invoke b s u v q ∧ Resume b s v q := by
  obtain ⟨t,pre,h⟩ := search e
  cases hit : selected q with
  | none =>
    obtain ⟨u,last,unchanged,pc,mem⟩ := absent e h hit
    exact ⟨u,u,pre.append last,.inl ⟨hit,rfl⟩,unchanged,pc,by simp [mem,expected,reference,hit]⟩
  | some i =>
    obtain ⟨u,last,args⟩ := found e h hit
    have cb := nested e hit args
    let v := PeerRelease.ARM64.roll u (PeerRelease.ARM64.callSites q.row)
    obtain ⟨loc,pc,_,mem,_,tr⟩ := PeerRelease.ARM64.call_execution cb
    have run := loc.observed
    have preserved := PeerRelease.ARM64.abi_roll u (PeerRelease.ARM64.callSites q.row)
    rw [tr,PeerRelease.ARM64.events,args.shape,args.slot,args.row] at run
    refine ⟨u,v,pre.append last,.inr ⟨i,hit,cb,args.shape,args.row,args.slot,args.ret,?_⟩,
      ⟨?_,?_,?_,?_⟩,pc.trans args.ret,?_⟩
    · simpa only [middle,hit,Option.map_some,Option.getD_some,leafTrace] using run
    · exact (congrArg State.status preserved.1).trans args.live
    · exact (congrArg State.sp preserved.1).trans args.stack
    · exact preserved.1.trans args.other
    · intro j hj a c d
      refine (preserved.2 j ?_).trans (args.regs j hj a c d)
      simp only [List.mem_cons,List.not_mem_nil,or_false]; bv_omega
    · change v.mem = _
      rw [show v.mem = _ from mem,PeerRelease.ARM64.expected,args.memory,args.row,args.slot,
        expected,reference,hit]

end Libp2p.PeerEvict.ARM64
