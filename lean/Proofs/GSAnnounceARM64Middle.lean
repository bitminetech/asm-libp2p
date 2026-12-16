import Proofs.GSAnnounceARM64Memory
namespace Libp2p.GSAnnounce.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)
variable {r : Entry} {rs : List Entry}
private theorem subEq (d : Word) (r : GSSendSub.Request)
    (p : HeapFree.ARM64.ptr t = HeapFree.ARM64.ptr s)
    (a : HeapFree.ARM64.arg t = HeapFree.ARM64.arg s)
    (m : t.mem = s.mem) (lk : t.readReg64 .lr = s.readReg64 .lr)
    (fp : t.readReg64 .x29 = s.readReg64 .x29) (sp : t.sp = s.sp) :
    GSSendSub.ARM64.result d t r = GSSendSub.ARM64.result d s r := by
  simp only [GSSendSub.reference,GSSendSub.ARM64.result,GSSendSub.ARM64.spills,GSSendSub.ARM64.reserve,
    GSSendSub.ARM64.publish,GSSendSub.ARM64.frame,GSSendSub.ARM64.ptr,
    GSSendSub.ARM64.arg,p,a,m,lk,fp,sp]

theorem callee {x : Entry} (e : GSSendSub.ARM64.CallBoundary b s x) :
    ∃ t, GSSendSub.ARM64.Run b s t x ∧ GSSendSub.ARM64.Preserved s t ∧
      t.mem = GSSendSub.ARM64.result b s x ∧ Stable (GSSendSub.ARM64.footprint s x) s.mem t.mem := by
  obtain ⟨v,body,ready,closed⟩ := GSSendSub.ARM64.executeBody e
  obtain ⟨t,exit,abi,status,mem⟩ := GSSendSub.ARM64.finish e ready closed
  refine ⟨t,⟨v,body,exit⟩,abi,mem,?_⟩
  rw [mem]
  exact thenWrite (widen (GSSendSub.ARM64.spilled s) (fun _ h => .inl (.inl h)))
    (widen closed (fun k z => z.elim (GSSendSub.ARM64.workInside s x k) (fun a => .inl (.inr (.inr a)))))

theorem nestedPtr (s : State) : HeapFree.ARM64.ptr (nested s) = ptr s := rfl
theorem nestedArg (s : State) : HeapFree.ARM64.arg (nested s) = arg s := rfl

theorem sent (x : Entry) (p : ptr t = ptr s) (a : input t = arg s)
    (sp : t.sp = frame s) (fp : t.readReg64 .x29 = frame s)
    (lk : t.readReg64 .lr = b+116) (mem : t.mem = m) :
    GSSendSub.ARM64.result (b-4016) t x = submit b s x m := by
  let v := (((nested s).writeReg64 .x29 (frame s)).writeReg64 .lr (b+116)).setMem m
  have hp : HeapFree.ARM64.ptr t = HeapFree.ARM64.ptr v := p
  have ha : HeapFree.ARM64.arg t = HeapFree.ARM64.arg v := a
  have hf : t.readReg64 .x29 = v.readReg64 .x29 := fp
  have hl : t.readReg64 .lr = v.readReg64 .lr := lk
  have hs : t.sp = v.sp := sp
  have hm : t.mem = v.mem := mem
  change _ = GSSendSub.ARM64.result (b-4016) v x
  exact subEq _ _ hp ha hm hl hf hs

theorem footprint (x : Entry) (p : ptr t = ptr s) (a : input t = arg s) (sp : t.sp = frame s) :
    GSSendSub.ARM64.footprint t x = GSSendSub.ARM64.footprint (nested s) x := by
  have hp : HeapFree.ARM64.ptr t = HeapFree.ARM64.ptr (nested s) := p
  have ha : HeapFree.ARM64.arg t = HeapFree.ARM64.arg (nested s) := a
  have hs : t.sp = (nested s).sp := sp
  simp only [HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64] at hp ha
  funext z
  simp only [GSSendSub.ARM64.footprint,GSSendSub.ARM64.owned,
    GSSendSub.ARM64.localBytes,GSSendSub.ARM64.frame,GSSendSub.ARM64.innerBytes,
    GSSendSub.ARM64.stateBytes,GSSendSub.ARM64.requestBytes,GSSendSub.ARM64.ptr,GSSendSub.ARM64.arg,
    HeapFree.ARM64.ptr,HeapFree.ARM64.arg,hs,State.readReg64,hp,ha]

theorem probed (z : Saved s q m) (a : Word) (r : Entry) (rs : List Entry) :
    Saved s q (checked s a r rs m) ∧
    peek (checked s a r rs m) (frame s+word 24) = a+184 ∧
    peek (checked s a r rs m) (frame s+word 32) = word rs.length ∧
    peek (checked s a r rs m) (frame s+word 48) = decision r := by
  obtain ⟨d,pos,num⟩ := savedPrepare z a r rs
  let v := prepared s a r rs m
  change Saved s q (poke v (frame s+word 48) (decision r)) ∧
    peek (poke v (frame s+word 48) (decision r)) (frame s+word 24) = _ ∧
    peek (poke v (frame s+word 48) (decision r)) (frame s+word 32) = _ ∧
    peek (poke v (frame s+word 48) (decision r)) (frame s+word 48) = _
  refine ⟨⟨packed d.stable 48 (decision r) (by decide),?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp (disch := decide) only [v,peek_self,peek_other,d.fp,d.lr,d.state,d.request,pos,num]

theorem returned (e : CallBoundary b s q) {a : Word} (z : Saved s q m)
    (member : r ∈ q.rows) (h : Stable (GSSendSub.ARM64.footprint (nested s) r) (checked s a r rs m) n) :
    Saved s q n ∧ peek n (frame s+word 24) = a+184 ∧ peek n (frame s+word 32) = word rs.length := by
  obtain ⟨d,pos,num,_⟩ := probed z a r rs
  have keep (i : Nat) (hi : i+8 ≤ 48) :
      peek n (frame s+word i) = peek (checked s a r rs m) (frame s+word i) :=
    kept h (fun _ hy w => e.reserved _ (subrange i hi hy) ⟨r,member,w⟩)
  exact ⟨⟨thenWrite d.stable (widen h (fun _ w => .inr ⟨r,member,w⟩)),
    (keep 0 (by decide)).trans d.fp,(keep 8 (by decide)).trans d.lr,
    (keep 16 (by decide)).trans d.state,(keep 40 (by decide)).trans d.request⟩,
    (keep 24 (by decide)).trans pos,(keep 32 (by decide)).trans num⟩

end Libp2p.GSAnnounce.ARM64
