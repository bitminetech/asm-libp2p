import Proofs.StreamOpenX86_64Equal

namespace Libp2p.StreamOpen.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

set_option maxHeartbeats 1200000
set_option linter.unusedVariables false

private theorem liftStreamNew (b : Word) (u v : Cpu) (q : Request)
    (m : u.mem = v.mem) (p : ptr u = ptr v) (key : arg u = arg v)
    (dest : out u = out v) (st : u.regs.rsp = v.regs.rsp) :
    StreamNew.X86_64.result b u (create q) = StreamNew.X86_64.result b v (create q) := by
  simp only [StreamNew.X86_64.result, StreamNew.X86_64.prepared, StreamNew.X86_64.fields, StreamNew.X86_64.saved, StreamNew.X86_64.link, StreamNew.X86_64.pair, StreamNew.X86_64.frame, StreamNew.X86_64.out, StreamNew.X86_64.ptr, StreamNew.X86_64.arg, m, p, key, st, dest]


private theorem liftStreamMsOut (b : Word) (u v : Cpu) (q : Request)
    (m : u.mem = v.mem) (p : ptr u = ptr v) (key : arg u = arg v)
    (dest : out u = out v) (st : u.regs.rsp = v.regs.rsp) :
    StreamMsOut.X86_64.result b u (hello q) = StreamMsOut.X86_64.result b v (hello q) := by
  exact StreamPropose.X86_64.gossipResult _ _ _ _ m p st


private theorem liftStreamPropose (b : Word) (u v : Cpu) (q : Request)
    (m : u.mem = v.mem) (p : ptr u = ptr v) (key : arg u = arg v)
    (dest : out u = out v) (st : u.regs.rsp = v.regs.rsp) :
    StreamPropose.X86_64.result b u q.offer = StreamPropose.X86_64.result b v q.offer := by
  unfold StreamPropose.X86_64.result
  split
  · apply StreamPropose.X86_64.gossipResult
    all_goals simp only [StreamPropose.X86_64.gsState, StreamPropose.X86_64.header, StreamPropose.X86_64.encoded, StreamPropose.X86_64.spill, StreamPropose.X86_64.pair, StreamPropose.X86_64.frame, StreamPropose.X86_64.ptr, StreamPropose.X86_64.slot, StreamMsOut.X86_64.ptr, m, st, p] <;> try rfl
  · apply StreamPropose.X86_64.appResult
    all_goals simp only [StreamPropose.X86_64.appState, StreamPropose.X86_64.application, StreamPropose.X86_64.pair, StreamPropose.X86_64.frame, StreamPropose.X86_64.ptr, StreamPropose.X86_64.slot, StreamMsProto.X86_64.ptr, m, st, p] <;> try rfl


private theorem liftStreamFree (b : Word) (u v : Cpu) (q : Request)
    (m : u.mem = v.mem) (p : ptr u = ptr v) (key : arg u = arg v)
    (dest : out u = out v) (st : u.regs.rsp = v.regs.rsp) :
    StreamFree.X86_64.result b u q.cleanup = StreamFree.X86_64.result b v q.cleanup := by
  have mar : StreamFree.X86_64.marshal b u = StreamFree.X86_64.marshal b v := by
    funext mem off
    simp only [StreamFree.X86_64.marshal, StreamFree.X86_64.frame, st, StreamFree.X86_64.link]
  simp only [StreamFree.X86_64.result, mar, StreamFree.X86_64.spills, StreamFree.X86_64.saved, StreamFree.X86_64.link, StreamFree.X86_64.frame, StreamFree.X86_64.ptr, StreamFree.X86_64.arg, m, p, key, st]


private theorem liftHeapFree (u v : Cpu) (q : Request)
    (m : u.mem = v.mem) (p : ptr u = ptr v) (key : arg u = arg v)
    (dest : out u = out v) (st : u.regs.rsp = v.regs.rsp) :
    HeapFree.X86_64.result u q.unused = HeapFree.X86_64.result v q.unused := by
  simp only [HeapFree.X86_64.result, m, p, key, st]

private theorem referenceCongr {f g h j k F G H J K : Mem → Mem} {p r P R : Word}
    {q : Request} {m n : Mem}
    (hf : ∀ x, f x = F x) (hg : ∀ x, g x = G x) (hh : ∀ x, h x = H x)
    (hj : ∀ x, j x = J x) (hk : ∀ x, k x = K x)
    (hp : p = P) (hr : r = R) (hm : m = n) :
    reference write f g h j k p r q m = reference write F G H J K P R q n := by
  rw [funext hf,funext hg,funext hh,funext hj,funext hk,hp,hr,hm]

theorem callerCongruence (b : Word) (u v : Cpu) (q : Request)
    (m : u.mem = v.mem) (p : ptr u = ptr v) (key : arg u = arg v)
    (dest : out u = out v) (st : u.regs.rsp = v.regs.rsp) :
    result b u q = result b v q := by
  unfold result
  unfold ptr at p
  unfold arg at key
  unfold out at dest
  refine referenceCongr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x
    have same := liftStreamNew (b-77872) (invoke u (b+125) (frame u+64) (frame u+88) (allocation u q x))
      (invoke v (b+125) (frame v+64) (frame v+88) (allocation v q x)) q
    have h := same (by simp only [invoke, frame, allocation, greeting, pack, ptr, arg, out, link, m, p, key, dest, st] <;> rfl) (by simp only [invoke, frame, allocation, greeting, pack, ptr, arg, out, link, m, p, key, dest, st] <;> rfl) (by simp only [invoke, frame, allocation, greeting, pack, ptr, arg, out, link, m, p, key, dest, st] <;> rfl) (by simp only [invoke, frame, allocation, greeting, pack, ptr, arg, out, link, m, p, key, dest, st] <;> rfl) (by simp only [invoke, frame, allocation, greeting, pack, ptr, arg, out, link, m, p, key, dest, st] <;> rfl)
    rw [h]
    simp only [frame, st]
  · intro x
    apply liftStreamMsOut
    all_goals simp only [invoke, frame, allocation, greeting, pack, ptr, arg, out, link, m, p, key, dest, st] <;> rfl
  · intro x
    apply liftStreamPropose
    all_goals simp only [invoke, frame, allocation, greeting, pack, ptr, arg, out, link, m, p, key, dest, st] <;> rfl
  · intro x
    apply liftStreamFree
    all_goals simp only [invoke, frame, allocation, greeting, pack, ptr, arg, out, link, m, p, key, dest, st] <;> rfl
  · intro x
    apply liftHeapFree
    all_goals simp only [invoke, frame, allocation, greeting, pack, ptr, arg, out, link, m, p, key, dest, st] <;> rfl
  all_goals simp only [initial, saved, inputs, invoke, frame, allocation, greeting, pack, ptr, arg, out, link, m, p, key, dest, st] <;> rfl

end Libp2p.StreamOpen.X86_64
