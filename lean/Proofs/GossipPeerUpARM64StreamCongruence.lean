import Proofs.StreamOpenARM64Equal

namespace Libp2p.StreamOpen.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

set_option maxHeartbeats 1200000
set_option linter.unusedVariables false

private theorem liftStreamNew (u v : State) (q : Request)
    (m : u.mem = v.mem) (p : ptr u = ptr v) (key : arg u = arg v)
    (dest : out u = out v) (st : u.sp = v.sp)
    (fp : u.readReg64 .x29 = v.readReg64 .x29) (lr : u.readReg64 .lr = v.readReg64 .lr) :
    StreamNew.ARM64.result u (create q) = StreamNew.ARM64.result v (create q) := by
  simp only [StreamNew.ARM64.result, StreamNew.ARM64.prepared, StreamNew.ARM64.fields, StreamNew.ARM64.saved, StreamNew.ARM64.inputs, StreamNew.ARM64.pair, StreamNew.ARM64.frame, StreamNew.ARM64.out, StreamNew.ARM64.ptr, StreamNew.ARM64.arg, m, p, key, st, fp, lr, dest]


private theorem liftStreamMsOut (b : Word) (u v : State) (q : Request)
    (m : u.mem = v.mem) (p : ptr u = ptr v) (key : arg u = arg v)
    (dest : out u = out v) (st : u.sp = v.sp)
    (fp : u.readReg64 .x29 = v.readReg64 .x29) (lr : u.readReg64 .lr = v.readReg64 .lr) :
    StreamMsOut.ARM64.result b u (hello q) = StreamMsOut.ARM64.result b v (hello q) := by
  exact StreamPropose.ARM64.gossipResult _ _ _ _ m p st fp lr


private theorem liftStreamPropose (b : Word) (u v : State) (q : Request)
    (m : u.mem = v.mem) (p : ptr u = ptr v) (key : arg u = arg v)
    (dest : out u = out v) (st : u.sp = v.sp)
    (fp : u.readReg64 .x29 = v.readReg64 .x29) (lr : u.readReg64 .lr = v.readReg64 .lr) :
    StreamPropose.ARM64.result b u q.offer = StreamPropose.ARM64.result b v q.offer := by
  unfold StreamPropose.ARM64.result
  split
  · apply StreamPropose.ARM64.gossipResult
    all_goals simp only [StreamPropose.ARM64.gsState, StreamPropose.ARM64.header, StreamPropose.ARM64.encoded, StreamPropose.ARM64.spill, StreamPropose.ARM64.pair, StreamPropose.ARM64.frame, StreamPropose.ARM64.ptr, StreamPropose.ARM64.saved, StreamMsOut.ARM64.ptr, m, st, p, fp, lr] <;> first | rfl | exact p
  · apply StreamPropose.ARM64.appResult
    all_goals simp only [StreamPropose.ARM64.appState, StreamPropose.ARM64.application, StreamPropose.ARM64.pair, StreamPropose.ARM64.frame, StreamPropose.ARM64.ptr, StreamPropose.ARM64.saved, StreamMsProto.ARM64.ptr, m, st, p, fp, lr] <;> first | rfl | exact p


private theorem liftStreamFree (b : Word) (u v : State) (q : Request)
    (m : u.mem = v.mem) (p : ptr u = ptr v) (key : arg u = arg v)
    (dest : out u = out v) (st : u.sp = v.sp)
    (fp : u.readReg64 .x29 = v.readReg64 .x29) (lr : u.readReg64 .lr = v.readReg64 .lr) :
    StreamFree.ARM64.result b u q.cleanup = StreamFree.ARM64.result b v q.cleanup := by
  have mar : StreamFree.ARM64.marshal u = StreamFree.ARM64.marshal v := by
    funext mem off
    simp only [StreamFree.ARM64.marshal, StreamFree.ARM64.frame, st]
  simp only [StreamFree.ARM64.result, mar, StreamFree.ARM64.spills, StreamFree.ARM64.saved, StreamFree.ARM64.pair, StreamFree.ARM64.frame, StreamFree.ARM64.ptr, StreamFree.ARM64.arg, m, p, key, st, fp, lr]


private theorem liftHeapFree (u v : State) (q : Request)
    (m : u.mem = v.mem) (p : ptr u = ptr v) (key : arg u = arg v)
    (dest : out u = out v) (st : u.sp = v.sp)
    (fp : u.readReg64 .x29 = v.readReg64 .x29) (lr : u.readReg64 .lr = v.readReg64 .lr) :
    HeapFree.ARM64.result u q.unused = HeapFree.ARM64.result v q.unused := by
  simp only [HeapFree.ARM64.result, HeapFree.ARM64.ptr, m, p, key, st, fp, lr]

private theorem referenceCongr {f g h j k F G H J K : Memory → Memory} {p r P R : Word}
    {q : Request} {m n : Memory}
    (hf : ∀ x, f x = F x) (hg : ∀ x, g x = G x) (hh : ∀ x, h x = H x)
    (hj : ∀ x, j x = J x) (hk : ∀ x, k x = K x)
    (hp : p = P) (hr : r = R) (hm : m = n) :
    reference Memory.write64 f g h j k p r q m = reference Memory.write64 F G H J K P R q n := by
  rw [funext hf,funext hg,funext hh,funext hj,funext hk,hp,hr,hm]

theorem callerCongruence (b : Word) (u v : State) (q : Request)
    (m : u.mem = v.mem) (p : ptr u = ptr v) (key : arg u = arg v)
    (dest : out u = out v) (st : u.sp = v.sp)
    (fp : u.readReg64 .x29 = v.readReg64 .x29) (lr : u.readReg64 .lr = v.readReg64 .lr) :
    result b u q = result b v q := by
  unfold result
  simp only [ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg] at p key dest
  simp [State.readReg64,RegFile.read,Reg.x29,Reg.lr] at p key dest fp lr
  refine referenceCongr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x
    have same := liftStreamNew (invoke u (b+100) (frame u+48) (frame u+72) (allocation u q x))
      (invoke v (b+100) (frame v+48) (frame v+72) (allocation v q x)) q
    have h := same (by simp [invoke, frame, allocation, greeting, pack, ptr, arg, out, State.writeReg64,State.readReg64,RegFile.read,RegFile.write,Reg.lr,Reg.x29,HeapFree.ARM64.ptr,HeapFree.ARM64.arg, m, p, key, dest, st,fp,lr]) (by simp [invoke, frame, allocation, greeting, pack, ptr, arg, out, State.writeReg64,State.readReg64,RegFile.read,RegFile.write,Reg.lr,Reg.x29,HeapFree.ARM64.ptr,HeapFree.ARM64.arg, m, p, key, dest, st,fp,lr]) (by simp [invoke, frame, allocation, greeting, pack, ptr, arg, out, State.writeReg64,State.readReg64,RegFile.read,RegFile.write,Reg.lr,Reg.x29,HeapFree.ARM64.ptr,HeapFree.ARM64.arg, m, p, key, dest, st,fp,lr]) (by simp [invoke, frame, allocation, greeting, pack, ptr, arg, out, State.writeReg64,State.readReg64,RegFile.read,RegFile.write,Reg.lr,Reg.x29,HeapFree.ARM64.ptr,HeapFree.ARM64.arg, m, p, key, dest, st,fp,lr]) (by simp [invoke, frame, allocation, greeting, pack, ptr, arg, out, State.writeReg64,State.readReg64,RegFile.read,RegFile.write,Reg.lr,Reg.x29,HeapFree.ARM64.ptr,HeapFree.ARM64.arg, m, p, key, dest, st,fp,lr]) (by simp [invoke, frame, allocation, greeting, pack, ptr, arg, out, State.writeReg64,State.readReg64,RegFile.read,RegFile.write,Reg.lr,Reg.x29,HeapFree.ARM64.ptr,HeapFree.ARM64.arg, m, p, key, dest, st,fp,lr]) (by simp [invoke, frame, allocation, greeting, pack, ptr, arg, out, State.writeReg64,State.readReg64,RegFile.read,RegFile.write,Reg.lr,Reg.x29,HeapFree.ARM64.ptr,HeapFree.ARM64.arg, m, p, key, dest, st,fp,lr])
    rw [h]
    simp [frame, st]
  · intro x
    apply liftStreamMsOut
    all_goals simp [invoke, frame, allocation, greeting, pack, ptr, arg, out, State.writeReg64,State.readReg64,RegFile.read,RegFile.write,Reg.lr,Reg.x29,HeapFree.ARM64.ptr,HeapFree.ARM64.arg, m, p, key, dest, st,fp,lr]
  · intro x
    apply liftStreamPropose
    all_goals simp [invoke, frame, allocation, greeting, pack, ptr, arg, out, State.writeReg64,State.readReg64,RegFile.read,RegFile.write,Reg.lr,Reg.x29,HeapFree.ARM64.ptr,HeapFree.ARM64.arg, m, p, key, dest, st,fp,lr]
  · intro x
    apply liftStreamFree
    all_goals simp [invoke, frame, allocation, greeting, pack, ptr, arg, out, State.writeReg64,State.readReg64,RegFile.read,RegFile.write,Reg.lr,Reg.x29,HeapFree.ARM64.ptr,HeapFree.ARM64.arg, m, p, key, dest, st,fp,lr]
  · intro x
    apply liftHeapFree
    all_goals simp [invoke, frame, allocation, greeting, pack, ptr, arg, out, State.writeReg64,State.readReg64,RegFile.read,RegFile.write,Reg.lr,Reg.x29,HeapFree.ARM64.ptr,HeapFree.ARM64.arg, m, p, key, dest, st,fp,lr]
  all_goals simp [initial, saved, inputs, pair, invoke, frame, allocation, greeting, pack, ptr, arg, out, State.writeReg64,State.readReg64,RegFile.read,RegFile.write,Reg.lr,Reg.x29,HeapFree.ARM64.ptr,HeapFree.ARM64.arg, m, p, key, dest, st,fp,lr]

end Libp2p.StreamOpen.ARM64
