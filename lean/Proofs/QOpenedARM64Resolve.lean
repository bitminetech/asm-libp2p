import Proofs.QConnOfARM64Equal
import Proofs.QOpenedARM64PathResolve
import Proofs.QOpenedARM64PathFound
import Proofs.QOpenedARM64LookupMemory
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

theorem resolvedSafe (b : Word) (s : State) (q : Request) :
    Stable (Rest s q) (spilled s) (resolved b s q) :=
  packet (savedSafe s q) (inbound q) 32 (by decide)

theorem resolvedEarly (b : Word) (s : State) (q : Request) :
    Stable (early s) s.mem (resolved b s q) :=
  (earlySaved s q).word (p:=frame s+72) (v:=inbound q)
    (fun _ h => .inl (frameWord s 72 (by decide) h))

theorem resolveConn (e : CallBoundary b s q) (tag : q.tag = 0) (d : Live s t (b+176))
    (mem : t.mem = saved s q) (x : arg t = ptr s) (y : ptr t = arg s) :
    ∃ u w v, Part b s q resolvePath t u ∧ Piece b s q u w .resolve ∧
      Part b s q foundPath w v ∧
      Live s v (if inbound q = 0 then (b+264) else (b+196)) ∧
      v.mem = resolved b s q ∧ v.readReg64 .x4 = inbound q := by
  obtain ⟨u,part,held,memory,p0,p1,p2,lr⟩ := stepResolve e d mem (savedSafe s q) x y
  have args : resolveArgs b s u q := ⟨⟨held.pc,held.running,held.sp,lr,p0,p1,held.fp,memory⟩,p2⟩
  have en := e.resolveEntry tag u args
  obtain ⟨w,run,_,site,top,status,_,mem,env,kept⟩ := QConnOf.ARM64.executes _ _ _ en
  have live : Live s w (b+188) := by
    refine ⟨site.trans lr,status.trans held.running,top.trans held.sp,
      (kept 29 (by decide)).trans held.fp,env.trans held.env,?_⟩
    intro k hk ha hb hc
    apply Eq.trans _ (held.regs k hk ha hb hc)
    apply kept
    have ne (j : BitVec 5) (hj : j.toNat < 16) : k ≠ j := by intro eq; subst k; omega
    simp [ne 0#5 (by decide),ne 1#5 (by decide),ne 2#5 (by decide),ne 3#5 (by decide),ne 4#5 (by decide),ne 5#5 (by decide),ne 6#5 (by decide),ne 7#5 (by decide),ne 8#5 (by decide),ne 9#5 (by decide),ne 10#5 (by decide),ne 11#5 (by decide),ne 12#5 (by decide),ne 13#5 (by decide),ne 14#5 (by decide),ne 15#5 (by decide)]
  have result : w.mem = resolved b s q := by
    rw [mem, QConnOf.ARM64.referenceMemory, memory, show QConnOf.ARM64.resultAddr u = frame s+72 from p2]
    rfl
  have value : Memory.read64 (resolved b s q) (frame s+72) = inbound q :=
    readWordWrite (saved s q) _ _
  obtain ⟨v,part2,d,m,h⟩ := stepFound e live result (resolvedSafe b s q) value
  exact ⟨u,w,v,part,⟨args,en,run⟩,part2,d,m,h⟩

end Libp2p.QOpened.ARM64
