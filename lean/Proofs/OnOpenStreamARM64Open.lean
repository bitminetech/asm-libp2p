import Proofs.OnOpenStreamARM64CopyCall
import Proofs.OnOpenStreamARM64PathSubmit
import Proofs.OnOpenStreamARM64PathInspectOpen
import Proofs.OnOpenStreamARM64Attempt
namespace Libp2p.OnOpenStream.ARM64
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

theorem openCall (e : CallBoundary b s q) (sel : selected q) (d : Live s t (b+204))
    (mem : t.mem = m) (cm : Copied b s q m)
    (ch : Stable (Contains (ptr s) q.extent) (copyMem b s q) m) :
    ∃ u w v, Part b s q submitPath t u ∧ Piece b s q u w .attempt ∧
      Part b s q inspectOpenPath w v ∧
      Live s v (if opened q = 0 then (b+272) else (b+348)) ∧
      v.mem = attempt b s m q.stream ∧ Stable (Rest s q) (spilled s) (attempt b s m q.stream) ∧
      Memory.read64 (attempt b s m q.stream) (frame s+40) = 4 ∧ StreamOpen.Correct q.stream := by
  have st := copySafe e sel.1 ch
  have h40 := (copyKeep e ch 40 (by decide)).trans (copySlot40 e sel.1)
  have h48 := (copyKeep e ch 48 (by decide)).trans (copySlot48 e sel.1)
  have h56 := (copyKeep e ch 56 (by decide)).trans (copySlot56 e sel.1)
  have h64 := (copyKeep e ch 64 (by decide)).trans (copySlot64 e sel.1)
  obtain ⟨u,part,held,memory,p0,p1,p2,lr⟩ := stepSubmit e d mem st sel h48 h56 h64
  have args : attemptArgs b s u q m := ⟨⟨held.pc,held.running,held.sp,lr,p0,p1,held.fp,memory⟩,p2⟩
  obtain ⟨w,child,d1,mw,change,why,ok⟩ := attemptReturn e args sel cm st h40 held
  obtain ⟨v,inspect,d2,mv,_⟩ := stepInspectOpen e d1 mw change (openingValue m b s q)
  exact ⟨u,w,v,part,child,inspect,d2,mv,change,why,ok⟩

end Libp2p.OnOpenStream.ARM64
