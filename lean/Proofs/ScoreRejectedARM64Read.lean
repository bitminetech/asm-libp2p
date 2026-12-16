import Proofs.ScoreRejectedARM64Memory
namespace Libp2p.ScoreRejected.ARM64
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
variable {r : Delivery} {rs : List Delivery}


theorem pop0 (e : CallBoundary b s q) (h : Saved s q m) :
    peek m (frame s) = s.readReg64 .x29 := by
  have hh := kept h (x:=frame s+word 0)
    (fun a z => e.reserved a (subrange 0 (by decide) z))
  simp [word] at hh
  refine hh.trans ?_
  unfold spills
  refine (freshWord (y:=frame s+16) (ptr s) ?_).trans ?_
  · intro a ha
    apply apart (p:=frame s) (i:=0) (j:=16) (by decide) (by decide) (by decide)
    simpa [word] using ha
  refine (freshWord (y:=frame s+8) (s.readReg64 .lr) ?_).trans ?_
  · intro a ha
    apply apart (p:=frame s) (i:=0) (j:=8) (by decide) (by decide) (by decide)
    simpa [word] using ha
  exact readWordWrite _ _ _

theorem pop8 (e : CallBoundary b s q) (h : Saved s q m) :
    peek m (frame s+8) = s.readReg64 .lr := by
  have hh := kept h (x:=frame s+word 8)
    (fun a z => e.reserved a (subrange 8 (by decide) z))
  simp [word] at hh
  refine hh.trans ?_
  unfold spills
  refine (freshWord (y:=frame s+16) (ptr s) ?_).trans ?_
  · intro a ha
    apply apart (p:=frame s) (i:=8) (j:=16) (by decide) (by decide) (by decide)
    simpa [word] using ha
  exact readWordWrite _ _ _

theorem pop16 (e : CallBoundary b s q) (h : Saved s q m) :
    peek m (frame s+16) = ptr s := by
  have hh := kept h (x:=frame s+word 16)
    (fun a z => e.reserved a (subrange 16 (by decide) z))
  simp [word] at hh
  refine hh.trans ?_
  unfold spills
  exact readWordWrite _ _ _

end Libp2p.ScoreRejected.ARM64
