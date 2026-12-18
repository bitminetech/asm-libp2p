import Proofs.OnPartialSendARM64Return
namespace Libp2p.GSSendPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

theorem handlerRun (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = 0 ∧ t.mem = result b s q ∧ Stable (footprint s q) s.mem t.mem := by
  obtain ⟨v,body,ready,closed⟩ := executeBody e
  obtain ⟨t,exit,abi,status,mem⟩ := finish e ready closed
  refine ⟨t,⟨v,body,exit⟩,abi,status,mem,?_⟩
  rw [mem]
  have st := thenWrite (widen (spilled s) (Q:=footprint s q) (fun _ h => .inl (.inl h)))
    (widen closed (fun x z => z.elim (workInside s q x) (fun a => .inl (.inr (.inr a)))))
  exact st

end Libp2p.GSSendPartial.ARM64

namespace Libp2p.OnPartialSend.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)


def Done (b : Word) (s t : State) (q : Request) :=
  Preserved s t ∧ ptr t = 0 ∧ Matches b s q t ∧ Footprint s t q

theorem close (e : CallBoundary b s q) (d : Live s t (b+232))
    (h : Stable (allBytes s q) s.mem t.mem) (eq : Matches b s q t)
    (fp : t.mem.read64 (frame s) = s.readReg64 .x29)
    (lr : t.mem.read64 (frame s+8) = s.readReg64 .lr) :
    ∃ v, Chain b s q t v finish ∧ Done b s v q := by
  obtain ⟨v,part,abi,zero,mem⟩ := restore e d.pc d.running d.sp d.env d.regs h fp lr
  refine ⟨v,⟨v,part,rfl⟩,abi,zero,?_,?_⟩
  · unfold Matches reference at eq ⊢
    cases sel : selection q <;> rw [sel] at eq <;> simpa only [mem] using eq
  · rw [Footprint,mem]
    exact ⟨h.1,h.2.2.2⟩

theorem unchanged (e : CallBoundary b s q) (d : Live s t (b+232))
    (mem : t.mem = m) (st : Stable (Contains (frame s+40) 40) (staged s) m)
    (no : selection q = none) :
    ∃ v, Chain b s q t v finish ∧ Done b s v q := by
  have same := scratchWrites st
  refine close e d ?_ ?_ ?_ ?_
  · rw [mem]
    exact widen same (fun _ h => .inl (.inl h))
  · rw [Matches,reference,no]
    simp only [mem]
    exact same.2.2.2
  · rw [mem]; exact keep0 e (restStack st q)
  · rw [mem]; exact keep8 e (restStack st q)

end Libp2p.OnPartialSend.ARM64
