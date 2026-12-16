import Proofs.SeenExpireARM64Memory
namespace Libp2p.SeenExpire.ARM64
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
variable {r : Row} {rs : List Row}


theorem pop0 (e : CallBoundary b s q) (h : Saved s q m) :
    peek m (frame s) = s.readReg64 .x29 := by
  have hh := kept h (x:=frame s+word 0)
    (fun a z => (e.reserved a (stackRange (j:=0) (by decide) z)).1)
  simp [word] at hh
  refine hh.trans ?_
  unfold spills
  refine (freshWord (y:=frame s+40) (count s) ?_).trans ?_
  · intro a ha
    apply apart (p:=frame s) (i:=0) (j:=40) (by decide) (by decide) (by decide)
    simpa [word] using ha
  refine (freshWord (y:=frame s+32) (input s) ?_).trans ?_
  · intro a ha
    apply apart (p:=frame s) (i:=0) (j:=32) (by decide) (by decide) (by decide)
    simpa [word] using ha
  refine (freshWord (y:=frame s+24) (arg s) ?_).trans ?_
  · intro a ha
    apply apart (p:=frame s) (i:=0) (j:=24) (by decide) (by decide) (by decide)
    simpa [word] using ha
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
    (fun a z => (e.reserved a (stackRange (j:=8) (by decide) z)).1)
  simp [word] at hh
  refine hh.trans ?_
  unfold spills
  refine (freshWord (y:=frame s+40) (count s) ?_).trans ?_
  · intro a ha
    apply apart (p:=frame s) (i:=8) (j:=40) (by decide) (by decide) (by decide)
    simpa [word] using ha
  refine (freshWord (y:=frame s+32) (input s) ?_).trans ?_
  · intro a ha
    apply apart (p:=frame s) (i:=8) (j:=32) (by decide) (by decide) (by decide)
    simpa [word] using ha
  refine (freshWord (y:=frame s+24) (arg s) ?_).trans ?_
  · intro a ha
    apply apart (p:=frame s) (i:=8) (j:=24) (by decide) (by decide) (by decide)
    simpa [word] using ha
  refine (freshWord (y:=frame s+16) (ptr s) ?_).trans ?_
  · intro a ha
    apply apart (p:=frame s) (i:=8) (j:=16) (by decide) (by decide) (by decide)
    simpa [word] using ha
  exact readWordWrite _ _ _

theorem pop16 (e : CallBoundary b s q) (h : Saved s q m) :
    peek m (frame s+16) = ptr s := by
  have hh := kept h (x:=frame s+word 16)
    (fun a z => (e.reserved a (stackRange (j:=16) (by decide) z)).1)
  simp [word] at hh
  refine hh.trans ?_
  unfold spills
  refine (freshWord (y:=frame s+40) (count s) ?_).trans ?_
  · intro a ha
    apply apart (p:=frame s) (i:=16) (j:=40) (by decide) (by decide) (by decide)
    simpa [word] using ha
  refine (freshWord (y:=frame s+32) (input s) ?_).trans ?_
  · intro a ha
    apply apart (p:=frame s) (i:=16) (j:=32) (by decide) (by decide) (by decide)
    simpa [word] using ha
  refine (freshWord (y:=frame s+24) (arg s) ?_).trans ?_
  · intro a ha
    apply apart (p:=frame s) (i:=16) (j:=24) (by decide) (by decide) (by decide)
    simpa [word] using ha
  exact readWordWrite _ _ _

theorem pop24 (e : CallBoundary b s q) (h : Saved s q m) :
    peek m (frame s+24) = arg s := by
  have hh := kept h (x:=frame s+word 24)
    (fun a z => (e.reserved a (stackRange (j:=24) (by decide) z)).1)
  simp [word] at hh
  refine hh.trans ?_
  unfold spills
  refine (freshWord (y:=frame s+40) (count s) ?_).trans ?_
  · intro a ha
    apply apart (p:=frame s) (i:=24) (j:=40) (by decide) (by decide) (by decide)
    simpa [word] using ha
  refine (freshWord (y:=frame s+32) (input s) ?_).trans ?_
  · intro a ha
    apply apart (p:=frame s) (i:=24) (j:=32) (by decide) (by decide) (by decide)
    simpa [word] using ha
  exact readWordWrite _ _ _

theorem pop32 (e : CallBoundary b s q) (h : Saved s q m) :
    peek m (frame s+32) = input s := by
  have hh := kept h (x:=frame s+word 32)
    (fun a z => (e.reserved a (stackRange (j:=32) (by decide) z)).1)
  simp [word] at hh
  refine hh.trans ?_
  unfold spills
  refine (freshWord (y:=frame s+40) (count s) ?_).trans ?_
  · intro a ha
    apply apart (p:=frame s) (i:=32) (j:=40) (by decide) (by decide) (by decide)
    simpa [word] using ha
  exact readWordWrite _ _ _

theorem pop40 (e : CallBoundary b s q) (h : Saved s q m) :
    peek m (frame s+40) = count s := by
  have hh := kept h (x:=frame s+word 40)
    (fun a z => (e.reserved a (stackRange (j:=40) (by decide) z)).1)
  simp [word] at hh
  refine hh.trans ?_
  unfold spills
  exact readWordWrite _ _ _

end Libp2p.SeenExpire.ARM64
