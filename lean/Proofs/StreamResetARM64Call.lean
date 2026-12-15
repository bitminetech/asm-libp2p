import Proofs.StreamResetARM64Setup

namespace Libp2p.StreamReset.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


variable {h : Node} {xs : List Node}

theorem edited (e : CallBoundary b s q) (d : ReadyAt b s t q (h::xs)) :
    Stable (dirty s q) (spills s q) (saved s t q h xs) :=
  (d.memory.word (p:=record (ptr s) q+88) (v:=head xs) (fun _ hx =>
    .inl (stateField s e.valid 88 rfl (by decide) hx))).word (fun _ hx => .inr hx)

theorem boundary (e : CallBoundary b s q) (d : ReadyAt b s t q (h::xs)) (a : Args b s t u q h xs) :
    HeapFree.ARM64.CallBoundary (b-35472) u h := by
  have z := d.atHead.1 h List.mem_cons_self
  have st : Stable (owned s q) s.mem u.mem := a.memory.symm ▸ stable (edited e d)
  have base := e.codeStart
  have upper := e.codeExtent
  have im := loaded e st ⟨15,by decide⟩
  change (b+60).toNat % 4 = 0 ∧ u.mem.canExec (b+60) 4 = true ∧ _ at im
  refine ⟨HeapFree.ARM64.image_transport e.callee (fun j => st.2.2.2 _ fun h =>
    (e.separate _ h).2.1 ⟨j,rfl⟩),by bv_omega,a.pc,a.live,z.valid,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change HeapFree.Inputs u.mem.read64 (ptr u) (arg u) h
    rw [a.memory,a.state,a.request]
    exact ⟨readWordWrite _ _ _, (laws e).fields e.valid d.atHead (scratch e _ _)⟩
  · change u.mem.canRead (arg u) 8 = true
    rw [a.request]
    exact st.2.1 _ _ (e.stack 24 (by decide)).1
  · intro i hi
    have pt : HeapFree.ARM64.ptr u = ptr s := a.state
    rw [pt]
    exact ⟨st.2.1 _ _ (e.rights _ (z.slot hi)).1,(st.2.2.1 _ _).trans (e.rights _ (z.slot hi)).2⟩
  · exact (show (arg u).toNat + 8 ≤ 2^64 by rw [a.request]; exact (alignment e).2.2)
  · exact (show (arg u).toNat % 8 = 0 by rw [a.request]; exact (alignment e).2.1)
  · exact (show (ptr u).toNat + h.extent ≤ 2^64 by rw [a.state,z.extent]; exact e.stateSpan)
  · exact (show (ptr u).toNat % 8 = 0 by rw [a.state]; exact e.stateAlignment)
  · rw [a.stack]; exact (alignment e).1
  · rintro x ⟨i,si,h⟩
    change Contains (ptr u+word i) 8 x at h
    rw [a.state] at h
    have h' := stateWord (z.slot si) h
    have g := e.separate _ (.inr h')
    change _ ∧ ¬Contains (arg u) 8 x ∧ _
    rw [a.request,a.link]
    exact ⟨g.2.1,fun v => e.disjoint _ h' (frameWord s 24 (by decide) v),
      fun v => g.1 (subrange 60 (by decide) v)⟩
  · intro i
    rw [a.link]
    have h : (HeapFree.word (4*i.val)).toNat < 228 := by
      rw [HeapFree.exactWord (by omega)]; omega
    bv_omega
  · rw [a.link]; exact im.2.1
  · rw [a.link]; exact im.1

theorem changes (z : Member q h) (m : Memory) :
    Stable (stateBytes s q) m (HeapFree.expected Memory.write64 (ptr s) h m) := by
  have applyAll (m : Memory) (xs : List HeapFree.Edit)
      (ok : ∀ x ∈ xs, HeapFree.Slot q.heap x.1) :
      Stable (stateBytes s q) m (HeapFree.applyEdits Memory.write64 (ptr s) m xs) := by
    induction xs generalizing m with
    | nil => exact Stable.refl _ _
    | cons x xs ih =>
      exact thenWrite ((Stable.refl _ m).word (fun _ h => stateWord (ok _ List.mem_cons_self) h))
        (ih _ (fun _ h => ok _ (List.mem_cons_of_mem _ h)))
  exact applyAll _ _ (fun _ hx => z.slot ((HeapFree.outcome z.valid).2.2 _ hx))

theorem resumeLoop (e : CallBoundary b s q) (d : ReadyAt b s t q (h::xs))
    (a : Args b s t u q h xs) {v : State} (abi : HeapFree.ARM64.Preserved u v)
    (mem : v.mem = HeapFree.ARM64.result u h) :
    ∃ w, Segment b v (resume b s) w ∧ ReadyAt b s w q xs ∧
      w.mem = release Memory.write64 (marshal s) (ptr s) q h xs t.mem := by
  have z := d.atHead.1 h List.mem_cons_self
  change v.mem = HeapFree.expected Memory.write64 (ptr u) h u.mem at mem
  rw [a.state,a.memory] at mem
  have st : Stable (dirty s q) (spills s q) v.mem := by
    rw [mem]
    exact thenWrite (edited e d) (widen (changes z _) (fun _ x => .inl x))
  have ah : AtHead q (ptr s) xs v.mem.read64 := by
    rw [mem]
    exact (laws e).tail e.valid d.atHead (scratch e _ _)
  have im := loaded e (stable st)
  have g := (stable st).2.1 _ _ (e.stack 16 (by decide)).1
  have gr := (stable st).2.1 _ _ (e.stack 32 (by decide)).1
  have pc := abi.1.trans a.link
  have sp : v.sp = frame s := (congrArg State.sp abi.2.1).trans a.stack
  have live : v.status = .Running := (congrArg State.status abi.2.1).trans a.live
  have align := spAlignedOf v (by rw [sp]; exact (alignment e).1)
  have value : v.mem.read64 (frame s+16) = ptr s :=
    (untouched st e 16 (by decide)).trans ((earlier (initialFrame s) (frame s) (record (ptr s) q) 16 32 (by decide) (by decide)).trans (readWordWrite _ _ _))
  let path : List (Fin 29) := [15,16,17]
  simp [State.spAligned,sp,word,HeapFree.word] at align g gr
  have loc : Located b v path := by
    simp [path,Located,allowed,scalar,address,r64,State.setPC,State.writeReg64,State.spAligned,pc,sp,live,im,g,gr,align]
  have recd : trace b v path = resume b s := by
    simp [path,trace,resume,scalar,address,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.writeReg64,MemWidth.bytes,evalAddrMode,State.readReg64,pc,sp]
  refine ⟨roll b v path,recd ▸ loc.run,⟨⟨live,sp,abi.2.1.trans a.other,?_⟩,rfl,st,?_,?_,ah⟩,mem⟩
  · intro i hi x y z
    have ne : i ≠ 0#5 := by intro eq; subst i; contradiction
    have ne12 : i ≠ 12#5 := by intro eq; subst i; contradiction
    refine Eq.trans ?_ ((abi.2.2 _ hi).trans (a.regs i hi x y z))
    simp [roll,path,scalar,address,r64,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,z,ne,ne12]
  · change v.mem.read64 (address v.sp 16) = ptr s
    rw [sp]; exact value
  · change v.mem.read64 (address v.sp 32) = _
    rw [sp]; exact storedRecord st e

end Libp2p.StreamReset.ARM64
