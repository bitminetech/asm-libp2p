import Proofs.SeenDropTailTransport
import Proofs.SeenDropTailARM64Start
namespace Libp2p.SeenDropTail.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem stable (h : Ready b s t q) :
    Stable (Contains (count s) 8) s.mem t.mem := by
  obtain ⟨_,_,_,_,_,_,_,_,mem,_⟩ := h
  rw [mem]
  exact (Stable.refl _ _).word (fun _ x => x)

theorem enter (e : CallBoundary b s q) (nz : q.used ≠ 0) (h : Ready b s t q) :
    IdxDel.ARM64.CallBoundary (b+24) t q.del := by
  have d := e.inner nz
  have st := stable h
  obtain ⟨pc,live,_,sp,idx,key,tab,lr,_⟩ := h
  have code := IdxDel.ARM64.image_transport d.code
    (n:=t.mem) (fun j => st.2.2.2 _ (e.bodyApart _ j.isLt))
  refine ⟨code,d.extent,pc,live,d.valid,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change IdxDel.Layout _ (ptr t) (arg t) (input t)
    rw [idx,key,tab]
    exact d.layout
  · change IdxDel.DataAt _ _ _ (ptr t) (arg t) (input t) _
    rw [idx,key,tab]
    exact transfer d.valid d.data e.separate (fun _ h => st.read64 h)
      (fun _ h => PeerEvict.ARM64.agreeRead32 _ _ _ (fun j hj => st.2.2.2 _ (h j hj))) st.read8
  · intro j hj
    change t.mem.canRead (arg t + _) _ = true
    rw [key]
    exact st.2.1 _ _ (d.header j hj)
  · intro i hi
    change t.mem.canRead (IdxDel.cell (ptr t) i) _ = true
    rw [idx]
    exact st.2.1 _ _ (d.slot i hi)
  · intro i hi
    change t.mem.canWrite (IdxDel.cell (ptr t) i) _ = true
    rw [idx,st.2.2.1]
    exact d.writes i hi
  · intro x hx
    obtain ⟨a,z⟩ := d.rows x hx
    change IdxDel.ARM64.input t = IdxDel.ARM64.input s at tab
    rw [tab]
    exact ⟨st.2.1 _ _ a,fun j hj => st.2.1 _ _ (z j hj)⟩
  · rw [sp]; exact e.stackAlignment
  · unfold IdxDel.ARM64.owned
    change ∀ a, Contains (ptr t) _ a → _ ∧ ¬Contains (t.readReg64 .lr) _ a ∧
      ¬Contains (arg t) _ a ∧ ¬Contains (input t) _ a
    rw [idx,lr,key,tab]
    exact d.separate
  · rw [lr]; exact d.outside
  · rw [lr]
    simpa only [Memory.canExec,Memory.allPerm,st.1] using e.returnExecutable
  · rw [lr]; exact e.returnAlignment

end Libp2p.SeenDropTail.ARM64
