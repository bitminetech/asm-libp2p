import Proofs.OnStreamResetARM64Memory
import Proofs.OnStreamResetARM64Setup
import Proofs.OnStreamResetInput
namespace Libp2p.OnStreamReset.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

structure Args (b : Word) (s t : State) (q : Request) : Prop where
  pc : t.pc = b+464
  state : ptr t = ptr s
  request : arg t = frame s+16
  ret : t.readReg64 .lr = b+100
  mem : t.mem = staged s q
  sp : t.sp = frame s
  live : t.status = .Running
  fp : t.readReg64 .x29 = frame s

theorem within (e : CallBoundary b s q) (a : Args b s t q) {x : Word}
    (h : StreamReset.ARM64.owned t q.reset x) :
    owned s q x ∧ ¬Contains (frame s+16) 8 x := by
  rcases h with h|h
  · change Contains (t.sp-48) 48 x at h
    rw [a.sp] at h
    refine ⟨.inl (subrange (n:=48) 0 (by decide) (by simpa [bottom] using h)),?_⟩
    rintro ⟨j,hj⟩
    obtain ⟨i,hi⟩ := h
    have := i.isLt
    have := j.isLt
    bv_omega
  change Contains (ptr t) q.reset.heap.extent x at h
  rw [a.state,←e.valid.extent] at h
  exact ⟨.inr h,fun z => e.disjoint x h (localWord s 16 (by decide) z)⟩

theorem boundary (e : CallBoundary b s q) (h : found q) (a : Args b s t q) :
    StreamReset.ARM64.CallBoundary (b+464) t q.reset := by
  have st : Stable (localBytes s) s.mem t.mem := by rw [a.mem]; exact stageStable _ _
  have im := loaded e (StreamReset.ARM64.widen st (fun _ z => .inl z)) ⟨25,by decide⟩
  change (b+100).toNat % 4 = 0 ∧ t.mem.canExec (b+100) 4 = true ∧ _ at im
  have top := e.codeExtent
  have sp := e.stackExtent
  have al := e.stackAlignment
  refine ⟨StreamReset.ARM64.image_transport e.reset (fun j => st.2.2.2 _ fun z =>
      (e.separate _ (.inl z)).2.1 ⟨j,rfl⟩),
    HeapFree.ARM64.image_transport e.heap (fun j => st.2.2.2 _ fun z =>
      (e.separate _ (.inl z)).2.2.1 ⟨j,rfl⟩),
    by bv_omega,e.codeStart,a.pc,a.live,e.valid.queue h,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change StreamReset.Inputs _ (ptr t) (arg t) _
    rw [a.state,a.request]
    apply inputAt e.valid h e.fields
    · rw [a.mem]; exact readWordWrite _ _ _
    exact fun i si => untouched e st (by rw [e.valid.extent]; exact si.2)
  · change t.mem.canRead (arg t) 8 = true
    rw [a.request]; exact st.2.1 _ _ (stack e 16 (by decide)).1
  · change (arg t).toNat + 8 ≤ 2^64
    rw [a.request]; unfold frame; bv_omega
  · change (arg t).toNat % 8 = 0
    rw [a.request]; unfold frame; bv_omega
  · intro i si
    have pt : StreamReset.ARM64.ptr t = ptr s := a.state
    rw [pt]
    exact ⟨st.2.1 _ _ (e.read i si.1 (by rw [e.valid.extent];exact si.2)),
      (st.2.2.1 _ _).trans (e.write i si)⟩
  · change (ptr t).toNat + _ ≤ _
    rw [a.state,←e.valid.extent];exact e.stateSpan
  · change (ptr t).toNat % 8 = _
    rw [a.state];exact e.stateAlignment
  · rw [a.sp];exact aligned e
  · rw [a.sp];unfold frame;bv_omega
  · intro i hi
    unfold StreamReset.ARM64.frame
    rw [a.sp]
    have g := e.stack i (by omega)
    exact ⟨st.2.1 _ _ g.1,(st.2.2.1 _ _).trans g.2⟩
  · intro x hx z
    change Contains (ptr t) q.reset.heap.extent x at hx
    rw [a.state,←e.valid.extent] at hx
    change Contains (t.sp-48) 48 x at z
    rw [a.sp] at z
    exact e.disjoint _ hx (subrange (n:=48) 0 (by decide) (by simpa [bottom] using z))
  · intro x hx
    obtain ⟨own,sep⟩ := within e a hx
    have g := e.separate _ own
    change _ ∧ _ ∧ ¬Contains (arg t) 8 x ∧ _
    rw [a.request,a.ret]
    exact ⟨g.2.1,g.2.2.1,sep,fun z => g.1 (subrange 100 (by decide) z)⟩
  · intro i
    rw [a.ret]
    have small : (StreamReset.word (4*i.val)).toNat < 116 := by
      rw [HeapFree.exactWord (by omega)];omega
    bv_omega
  · rw [a.ret]; exact im.2.1
  · rw [a.ret]; exact im.1

end Libp2p.OnStreamReset.ARM64
