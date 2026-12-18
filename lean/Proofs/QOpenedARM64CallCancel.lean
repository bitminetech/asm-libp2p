import Proofs.StreamAbortARM64Equal
import Proofs.QOpenedARM64LookupAgreement
import Proofs.QOpenedARM64Stable
import Proofs.QOpenedARM64PathCancel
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

theorem callCancel (e : CallBoundary b s q) (ok : decision q = .abort) (d : Live s t (b+152))
    (m : t.mem = looked b s q) (x : arg t = ptr s) :
    ∃ u w, Part b s q cancelPath t u ∧ Piece b s q u w .cancel ∧ Live s w (b+172) ∧
      w.mem = abortStream b s (looked b s q) q.abort ∧ Stable (Rest s q) (spilled s) w.mem := by
  obtain ⟨u,part,held,memory,p0,p1,p2,lr⟩ := stepCancel e d m (lookedSafe b s q) x
  have args : cancelArgs b s u q := ⟨⟨held.pc,held.running,held.sp,lr,p0,p1,held.fp,memory⟩,p2⟩
  have en := e.cancelEntry ok u args
  obtain ⟨w,run,abi,_,mw,foot,_⟩ := StreamAbort.ARM64.verified en
  have site := args.1
  have live : Live s w (b+172) := by
    obtain ⟨pc,env,keep⟩ := abi
    exact ⟨pc.trans site.ret,(congrArg State.status env).trans site.running,
      (congrArg State.sp env).trans site.sp,(keep 29 (by decide)).trans held.fp,
      env.trans held.env,fun j hj a b c => (keep j hj).trans (held.regs j hj a b c)⟩
  refine ⟨u,w,part,⟨args,en,run⟩,live,?_,?_⟩
  · rw [mw]
    let v := invoke s (b+172) (ptr s) (frame s+48) (out s) (cancelMem s (looked b s q))
    have memory' : u.mem = v.mem := memory
    have p : u.readReg64 .x0 = v.readReg64 .x0 := p0
    have dest : u.readReg64 .x2 = v.readReg64 .x2 := p2
    have ret' : u.readReg64 .lr = v.readReg64 .lr := lr
    have fp' : u.readReg64 .x29 = v.readReg64 .x29 := held.fp
    have sp' : u.sp = v.sp := held.sp
    change StreamAbort.ARM64.result (b-44048) u q.abort = StreamAbort.ARM64.result (b-44048) v q.abort
    simp [State.readReg64,RegFile.read,Reg.x29,Reg.lr] at p dest ret' fp'
    have mar : StreamReset.ARM64.marshal (StreamAbort.ARM64.nested (b-44048) u q.abort) = StreamReset.ARM64.marshal (StreamAbort.ARM64.nested (b-44048) v q.abort) := by
      funext n f
      simp [StreamAbort.ARM64.result,StreamAbort.ARM64.nested,StreamAbort.ARM64.pending,StreamAbort.ARM64.actions,StreamAbort.ARM64.frame,StreamAbort.ARM64.pair,StreamReset.ARM64.result,StreamReset.ARM64.spills,StreamReset.ARM64.initialFrame,StreamReset.ARM64.marshal,StreamReset.ARM64.frame,StreamReset.ARM64.ptr,HeapFree.ARM64.ptr,State.setMem,State.setPC,State.writeReg64,
      State.readReg64,RegFile.read,RegFile.write,Reg.x29,Reg.lr,memory',sp',p,dest,fp',ret']
    unfold StreamAbort.ARM64.result StreamReset.ARM64.result
    rw [mar]
    simp [StreamAbort.ARM64.result,StreamAbort.ARM64.nested,StreamAbort.ARM64.pending,StreamAbort.ARM64.actions,StreamAbort.ARM64.frame,StreamAbort.ARM64.pair,StreamReset.ARM64.result,StreamReset.ARM64.spills,StreamReset.ARM64.initialFrame,StreamReset.ARM64.marshal,StreamReset.ARM64.frame,StreamReset.ARM64.ptr,HeapFree.ARM64.ptr,State.setMem,State.setPC,State.writeReg64,
      State.readReg64,RegFile.read,RegFile.write,Reg.x29,Reg.lr,memory',sp',p,dest,fp',ret']
  · have delta : Stable (StreamAbort.ARM64.owned u q.abort) u.mem w.mem := by
      apply stableOf foot.1 _ foot.2
      intro a k h
      rw [mw]
      exact StreamAbort.ARM64.readable _ q.abort ((StreamAbort.ARM64.changes en).2.1 _ _ h)
    rw [site.mem] at delta
    apply thenWrite (packet (lookedSafe b s q) 4 24 (by decide))
    apply widen delta
    intro y hy
    exact .inr (e.cancelSpace ok u args y hy)

end Libp2p.QOpened.ARM64
