import Proofs.QResetARM64Equal
import Proofs.QOpenedARM64Stable
import Proofs.QOpenedARM64PathReject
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

theorem callReject (e : CallBoundary b s q) (ok : rejects q) (d : Live s t (b+272))
    (m : t.mem = pending b s q) (st : Stable (Rest s q) (spilled s) (pending b s q)) (events : Memory.read64 (pending b s q) (ptr s+1504) = word q.events) :
    ∃ u w, Part b s q rejectPath t u ∧ Piece b s q u w .reject ∧ Live s w (b+292) ∧
      w.mem = resetStream b s q (pending b s q) (reset q) ∧ Stable (Rest s q) (spilled s) w.mem := by
  obtain ⟨u,part,held,memory,p0,p1,lr⟩ := stepReject e d m st events
  have args : rejectArgs b s u q := ⟨held.pc,held.running,held.sp,lr,p0,p1,held.fp,memory⟩
  have en := e.rejectEntry ok u args
  obtain ⟨w,run,_,mem,site,top,status,kept,_,env⟩ := QReset.ARM64.execute en
  have live : Live s w (b+292) := by
    refine ⟨site.trans lr,status.trans held.running,top.trans held.sp,
      (kept 29 (by decide)).trans held.fp,env.trans held.env,?_⟩
    intro k hk ha hb hc
    apply Eq.trans _ (held.regs k hk ha hb hc)
    apply kept
    have ne (j : BitVec 5) (hj : j.toNat < 16) : k ≠ j := by intro eq; subst k; omega
    simp [ne 0#5 (by decide),ne 1#5 (by decide),ne 2#5 (by decide),ne 3#5 (by decide),ne 4#5 (by decide),ne 5#5 (by decide),ne 6#5 (by decide),ne 7#5 (by decide),ne 8#5 (by decide),ne 9#5 (by decide),ne 10#5 (by decide),ne 11#5 (by decide),ne 12#5 (by decide),ne 13#5 (by decide),ne 14#5 (by decide),ne 15#5 (by decide)]
  refine ⟨u,w,part,⟨args,en,run⟩,live,?_,?_⟩
  · rw [mem]
    let v := invoke s (b+292) (ptr s+word q.events) (frame s+40) (0) (pending b s q)
    have memory' : u.mem = v.mem := memory
    have p : u.readReg64 .x0 = v.readReg64 .x0 := p0
    have ret' : u.readReg64 .lr = v.readReg64 .lr := lr
    have fp' : u.readReg64 .x29 = v.readReg64 .x29 := held.fp
    have sp' : u.sp = v.sp := held.sp
    change QReset.ARM64.finalMemory u (reset q) = QReset.ARM64.finalMemory v (reset q)
    simp only [QReset.ARM64.finalMemory,QReset.ARM64.queueWord,QReset.ARM64.stackWrites,QReset.ARM64.slot,QReset.ARM64.frame,QReset.ARM64.events,memory',p,sp',fp',ret']
  · have space := e.rejectSpace ok u args
    have delta : Stable (Rest s q) u.mem (QReset.ARM64.finalMemory u (reset q)) := by
      apply stableOf (QReset.ARM64.perm_final _ _ ·)
      · intro x k h
        unfold QReset.ARM64.finalMemory
        split <;> unfold QReset.ARM64.stackWrites <;>
          repeat' first | exact h | apply PeerEvict.ARM64.writeWordReadable
      intro x hx
      exact QReset.ARM64.outside_final _ _ _ (fun a => hx (.inr (space x (.inl a))))
        (fun a => hx (.inr (space x (.inr a))))
    rw [mem]
    rw [memory] at delta
    exact thenWrite (st) delta

end Libp2p.QOpened.ARM64
