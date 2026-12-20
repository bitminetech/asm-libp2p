import Proofs.PeerScoreARM64Headers
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


structure Preserved (t u : State) : Prop where
  ambientEq : ambient u = ambient t
  high : ∀ i : BitVec 5, 18 ≤ i.toNat → u.readReg64 (.gpr i) = t.readReg64 (.gpr i)

theorem Preserved.keeps (q : Preserved t u) : kept t u :=
  ⟨congrArg (fun a : State => { a with sp := 0, fpsr := 0, vregs := VRegFile.empty }) q.ambientEq,
    q.high 18 (by decide),fun i _ _ => congrArg (fun a => a.readVReg128 i) q.ambientEq⟩

theorem Preserved.fp (q : Preserved t u) (i : BitVec 5) : u.readVReg64 i = t.readVReg64 i :=
  congrArg (fun a => a.readVReg64 i) q.ambientEq

theorem Preserved.ctx (q : Preserved t u) (cur : Context c t) : Context c u :=
  ⟨(q.high 27 (by decide)).trans cur.state,(q.high 19 (by decide)).trans cur.peer,
    (q.high 23 (by decide)).trans cur.now,(q.high 26 (by decide)).trans cur.output⟩

theorem Preserved.cursor (q : Preserved t u) {i} (cur : Cursor c t i) : Cursor c u i :=
  ⟨q.ctx cur.toContext,(q.high 20 (by decide)).trans cur.index,
    (q.high 21 (by decide)).trans cur.topic,(q.high 22 (by decide)).trans cur.limit⟩

theorem Preserved.resume (q : Preserved t u) (e : Boundary c s) {b stop : Word}
    (h : At c s t b) (pc : u.pc = stop)
    (k : Nat) (lo : 96 ≤ k) (hi : k < 160) (al : k % 8 = 0) (v : Word)
    (mem : u.mem = t.mem.write64 (c.frame+word k) v) :
    At c s u stop ∧ u.mem.read64 (c.frame+word k) = v := by
  have st : u.status = t.status := by exact (show (ambient u).status = (ambient t).status from congrArg State.status q.ambientEq)
  have sp : u.sp = t.sp := by exact (show (ambient u).sp = (ambient t).sp from congrArg State.sp q.ambientEq)
  refine ⟨⟨⟨st.trans h.live,?_,h.keep.trans q.keeps,?_⟩,pc,sp.trans h.stack⟩,?_⟩
  · rw [mem];exact Same.writeAt e h.frame (.inl (c.localAt k hi al)) v
  · rw [mem];exact Saved.scratch e h.saved k lo hi al v
  · rw [mem];exact RandomBlock.store_load _ _ _

end Libp2p.PeerScore.ARM64
