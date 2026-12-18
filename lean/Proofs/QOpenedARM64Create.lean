import Proofs.QOpenedReadSlot
import Proofs.StreamOpenARM64Stable
import Proofs.StreamNewARM64Equal
import Proofs.QOpenedARM64PathCreate
import Proofs.QOpenedARM64PathMade
import Proofs.QOpenedARM64Resolve
namespace Libp2p.QOpened.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)


theorem slotRead (e : CallBoundary b s q) (ok : decision q = .create) :
    Memory.read64 (createStream b s (resolved b s q) q.create) (frame s+48) = allocated q := by
  unfold createStream StreamNew.ARM64.result
  apply readSlot Memory.write64 Memory.read64 (e.valid.create ok) (ptr s) (frame s+48) _
    (fun m => readWordWrite m _)
  intro m x j _ hj
  have step : Stable (Contains (ptr s) q.create.extent) m (Memory.write64 m (ptr s+word j) x) :=
    (Stable.refl _ _).word (fun _ h => subrange j hj h)
  rw [(e.valid.inboundRequest ok).1] at step
  exact step.read64 (fun k hk u => e.stackApart _ (frameWord s 48 (by decide) ⟨⟨k,hk⟩,rfl⟩) u)

theorem allocate (e : CallBoundary b s q) (ok : decision q = .create)
    (d : Live s t (b+228)) (mem : t.mem = resolved b s q)
    (p : arg t = ptr s) (wire : t.readReg64 .x4 = q.wire) :
    ∃ u w v, Part b s q createPath t u ∧ Piece b s q u w .create ∧
      Part b s q madePath w v ∧
      Live s v (if allocated q = 0 then (b+264) else (b+260)) ∧
      v.mem = createStream b s (resolved b s q) q.create ∧ v.readReg64 .x4 = allocated q ∧
      Stable (Rest s q) (spilled s) (createStream b s (resolved b s q) q.create) := by
  obtain ⟨u,part,held,memory,p0,p1,p2,lr⟩ := stepCreate e d mem (resolvedSafe b s q) p wire
  have args : createArgs b s u q := ⟨⟨held.pc,held.running,held.sp,lr,p0,p1,held.fp,memory⟩,p2⟩
  have en := e.createEntry ok u args
  obtain ⟨w,run,abi,_,mw,foot⟩ := StreamNew.ARM64.verified en
  have site := args.1
  have live : Live s w (b+252) := by
    obtain ⟨pc,env,keep⟩ := abi
    exact ⟨pc.trans site.ret,(congrArg State.status env).trans site.running,
      (congrArg State.sp env).trans site.sp,(keep 29 (by decide)).trans held.fp,
      env.trans held.env,fun j hj a b c => (keep j hj).trans (held.regs j hj a b c)⟩
  have result : w.mem = createStream b s (resolved b s q) q.create := by
    rw [mw,createStream,(e.valid.inboundRequest ok).2.2.1]
    let v := invoke s (b+252) (ptr s) (frame s+72) (frame s+48) (createMem s (resolved b s q) q.wire)
    have m : u.mem = v.mem := site.mem
    have p : arg u = arg v := site.state
    have key : ptr u = ptr v := site.input
    have st : u.sp = v.sp := site.sp
    have fp : u.readReg64 .x29 = v.readReg64 .x29 := site.fp
    have lr : u.readReg64 .lr = v.readReg64 .lr := site.ret
    have dest : out u = out v := p2
    change StreamNew.ARM64.result u q.create = StreamNew.ARM64.result v q.create
    simp only [arg,ptr,HeapFree.ARM64.arg,HeapFree.ARM64.ptr] at p key
    simp only [HeapFree.ARM64.arg,HeapFree.ARM64.ptr,StreamNew.ARM64.result, StreamNew.ARM64.prepared, StreamNew.ARM64.fields, StreamNew.ARM64.saved, StreamNew.ARM64.inputs, StreamNew.ARM64.pair, StreamNew.ARM64.frame, StreamNew.ARM64.out, StreamNew.ARM64.ptr, StreamNew.ARM64.arg, m, p, key, st, fp, lr, dest]
  have change : Stable (StreamNew.ARM64.owned u q.create) u.mem w.mem := by
    rw [mw]
    exact StreamNew.ARM64.openStable en
  rw [site.mem,result] at change
  have stable : Stable (Rest s q) (spilled s) (createStream b s (resolved b s q) q.create) := by
    apply thenWrite (packet (packet (resolvedSafe b s q) q.wire 40 (by decide)) 0 48 (by decide))
    apply widen change
    intro x hx
    rcases e.createSpace ok u args x hx with h|h
    · exact .inr h
    · have eq : frame s+48 = frame s+40+word 8 := by unfold word; bv_omega
      rw [eq] at h
      exact .inl (subrange 8 (by decide) h)
  obtain ⟨v,part2,d,m,h⟩ := stepMade e live result stable (slotRead e ok)
  exact ⟨u,w,v,part,⟨args,en,run⟩,part2,d,m,h,stable⟩

end Libp2p.QOpened.ARM64
