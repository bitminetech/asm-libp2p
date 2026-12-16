import Proofs.AddFromListARM64Memory
namespace Libp2p.AddFromList.ARM64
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
private theorem graftEq (d : Word) (r : GSSendGraft.Request)
    (p : HeapFree.ARM64.ptr t = HeapFree.ARM64.ptr s)
    (a : HeapFree.ARM64.arg t = HeapFree.ARM64.arg s)
    (m : t.mem = s.mem) (lk : t.readReg64 .lr = s.readReg64 .lr)
    (fp : t.readReg64 .x29 = s.readReg64 .x29) (sp : t.sp = s.sp) :
    GSSendGraft.ARM64.result d t r = GSSendGraft.ARM64.result d s r := by
  simp only [GSSendGraft.reference,GSSendGraft.ARM64.result,GSSendGraft.ARM64.spills,GSSendGraft.ARM64.reserve,
    GSSendGraft.ARM64.publish,GSSendGraft.ARM64.frame,GSSendGraft.ARM64.ptr,
    GSSendGraft.ARM64.arg,p,a,m,lk,fp,sp]

theorem callee {x : Entry} (e : MeshAdd.ARM64.CallBoundary b s x) :
    ∃ t, MeshAdd.ARM64.Run b s t x ∧ MeshAdd.ARM64.Preserved s t ∧
      t.mem = MeshAdd.ARM64.result b s x ∧ Stable (MeshAdd.ARM64.owned s x) s.mem t.mem := by
  obtain ⟨a,init,h,lk,p,z⟩ := MeshAdd.ARM64.beginHeader e
  obtain ⟨w,call,eq,ready,zero,d⟩ := MeshAdd.ARM64.invoke e h lk p z
  obtain ⟨t,last,abi,_,mem⟩ := MeshAdd.ARM64.finish e ready zero d
  refine ⟨t,⟨a,w,init,call,eq,last⟩,abi,mem,?_⟩
  rw [mem]
  exact MeshAdd.ARM64.full d

theorem nestedPtr (s : State) : HeapFree.ARM64.ptr (nested s) = ptr s := rfl
theorem nestedArg (s : State) : HeapFree.ARM64.arg (nested s) = arg s := rfl

theorem sent (x : Entry) (p : ptr t = ptr s) (a : input t = arg s)
    (sp : t.sp = frame s) (fp : t.readReg64 .x29 = frame s)
    (lk : t.readReg64 .lr = b+76) (mem : t.mem = m) :
    MeshAdd.ARM64.result (b-28128) t x = submit b s x m := by
  let v := (((nested s).writeReg64 .x29 (frame s)).writeReg64 .lr (b+76)).setMem m
  have hp : HeapFree.ARM64.ptr t = HeapFree.ARM64.ptr v := p
  have ha : HeapFree.ARM64.arg t = HeapFree.ARM64.arg v := a
  have hf : t.readReg64 .x29 = v.readReg64 .x29 := fp
  have hl : t.readReg64 .lr = v.readReg64 .lr := lk
  have hs : t.sp = v.sp := sp
  have hm : t.mem = v.mem := mem
  change _ = MeshAdd.ARM64.result (b-28128) v x
  simp only [MeshAdd.ARM64.result,MeshAdd.reference,MeshAdd.ARM64.send,
    MeshAdd.ARM64.spills,MeshAdd.ARM64.frame,MeshAdd.ARM64.ptr,MeshAdd.ARM64.arg,hp,ha,hs,hf,hl,hm]
  apply graftEq
  · exact hp
  · exact ha
  · rfl
  · rfl
  · rfl
  · exact congrArg (fun p : Word => p-16) hs

theorem footprint (x : Entry) (p : ptr t = ptr s) (a : input t = arg s) (sp : t.sp = frame s) :
    MeshAdd.ARM64.owned t x = MeshAdd.ARM64.owned (nested s) x := by
  have hp : HeapFree.ARM64.ptr t = HeapFree.ARM64.ptr (nested s) := p
  have ha : HeapFree.ARM64.arg t = HeapFree.ARM64.arg (nested s) := a
  have hs : t.sp = (nested s).sp := sp
  simp only [HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64] at hp ha
  funext z
  simp only [MeshAdd.ARM64.owned,MeshAdd.ARM64.localBytes,MeshAdd.ARM64.frame,
    MeshAdd.ARM64.edits,GSSendGraft.ARM64.footprint,GSSendGraft.ARM64.owned,
    GSSendGraft.ARM64.localBytes,GSSendGraft.ARM64.frame,GSSendGraft.ARM64.innerBytes,
    GSSendGraft.ARM64.stateBytes,GSSendGraft.ARM64.requestBytes,
    MeshAdd.ARM64.nested,GSSendGraft.ARM64.ptr,GSSendGraft.ARM64.arg,HeapFree.ARM64.ptr,
    HeapFree.ARM64.arg,hs,State.readReg64,hp,ha]

theorem returned (e : CallBoundary b s q) {a : Word} (z : Saved s q m)
    (member : r ∈ q.rows) (h : Stable (MeshAdd.ARM64.owned (nested s) r) (prepared s a r rs m) n) :
    Saved s q n ∧ peek n (frame s+word 24) = a+4 ∧ peek n (frame s+word 32) = word rs.length := by
  obtain ⟨d,pos,num⟩ := savedPrepare z a r rs
  have keep (i : Nat) (hi : i+8 ≤ 48) :
      peek n (frame s+word i) = peek (prepared s a r rs m) (frame s+word i) :=
    kept h (fun _ hy w => e.reserved _ (subrange i hi hy) ⟨r,member,w⟩)
  exact ⟨⟨thenWrite d.stable (widen h (fun _ w => .inr ⟨r,member,w⟩)),
    (keep 0 (by decide)).trans d.fp,(keep 8 (by decide)).trans d.lr,
    (keep 16 (by decide)).trans d.state,(keep 40 (by decide)).trans d.request⟩,
    (keep 24 (by decide)).trans pos,(keep 32 (by decide)).trans num⟩

end Libp2p.AddFromList.ARM64
