import Proofs.QStreamBindARM64Equal
import Proofs.QOpenedARM64Stable
import Proofs.QOpenedARM64PathBind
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

theorem callBind (e : CallBoundary b s q) (ok : binds q) (d : Live s t (b+296))
    (m : t.mem = pending b s q) (st : Stable (Rest s q) (spilled s) (pending b s q)) :
    ∃ u w, Part b s q bindPath t u ∧ Piece b s q u w .bind ∧ Live s w (b+308) ∧
      w.mem = bindStream b s (pending b s q) q.binding ∧ Stable (Rest s q) (spilled s) w.mem := by
  obtain ⟨u,part,held,memory,p0,p1,lr⟩ := stepBind e d m st
  have args : bindArgs b s u q := ⟨held.pc,held.running,held.sp,lr,p0,p1,held.fp,memory⟩
  have en := e.bindEntry ok u args
  obtain ⟨w,run,_,site,top,status,_,mem,env,kept⟩ := QStreamBind.ARM64.executes _ _ _ en
  have live : Live s w (b+308) := by
    refine ⟨site.trans lr,status.trans held.running,top.trans held.sp,
      (kept 29 (by decide)).trans held.fp,env.trans held.env,?_⟩
    intro k hk ha hb hc
    apply Eq.trans _ (held.regs k hk ha hb hc)
    apply kept
    have ne (j : BitVec 5) (hj : j.toNat < 16) : k ≠ j := by intro eq; subst k; omega
    simp [ne 0#5 (by decide),ne 1#5 (by decide),ne 2#5 (by decide),ne 3#5 (by decide),ne 4#5 (by decide),ne 5#5 (by decide),ne 6#5 (by decide),ne 7#5 (by decide),ne 8#5 (by decide),ne 9#5 (by decide),ne 10#5 (by decide),ne 11#5 (by decide),ne 12#5 (by decide),ne 13#5 (by decide),ne 14#5 (by decide),ne 15#5 (by decide)]
  refine ⟨u,w,part,⟨args,en,run⟩,live,?_,?_⟩
  · rw [mem]
    let v := invoke s (b+308) (ptr s) (frame s+40) (0) (pending b s q)
    have memory' : u.mem = v.mem := memory
    have p : u.readReg64 .x0 = v.readReg64 .x0 := p0
    change QStreamBind.ARM64.referenceMemory u q.binding = QStreamBind.ARM64.referenceMemory v q.binding
    simp only [QStreamBind.ARM64.referenceMemory,QStreamBind.ARM64.handleAddr,QStreamBind.ARM64.stateAddr,memory',p]
  · have space := e.bindSpace ok u args
    have delta : Stable (Rest s q) u.mem (QStreamBind.ARM64.referenceMemory u q.binding) := by
      obtain ⟨_,_,eq,_,away⟩ := QStreamBind.ARM64.equal.memorySafety _ _ _ en
      rw [eq] at away
      apply stableOf
      · intro x
        unfold QStreamBind.ARM64.referenceMemory
        split <;> simp only [Memory.write32,Memory.write64,write8_perm]
      · intro x k h
        unfold QStreamBind.ARM64.referenceMemory
        split
        · exact PeerEvict.ARM64.writeWordReadable _ _ _ h
        · unfold Memory.write32
          repeat apply PeerEvict.ARM64.writeByteReadable
          exact h
      intro x hx
      exact away x (fun h => hx (.inr (space x h)))
    rw [mem]
    rw [memory] at delta
    exact thenWrite (st) delta

end Libp2p.QOpened.ARM64
