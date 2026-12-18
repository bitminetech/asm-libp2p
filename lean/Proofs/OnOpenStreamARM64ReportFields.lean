import Proofs.OnOpenStreamARM64Action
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

theorem holdBody (v : Valid q) (fit : ShellEvent.Fits (action q))
    (k : Nat) (hk : k+8 ≤ 24) (j : Nat) (hj : j+8 ≤ 32) (x : Word) :
    Memory.read64 (Memory.write64 m (ShellEvent.dest (out s) (action q)+word j) x) (out s+word k) =
      Memory.read64 m (out s+word k) := by
  obtain ⟨head,bound,size⟩ := actionSpan v fit
  have h := readDisjoint (a:=out s) (m:=m) k (q.offset+q.used + j) (by omega) (by omega) (by omega) x
  simpa only [ShellEvent.dest,ShellEvent.Request.cursor,action,word,BitVec.ofNat_add,BitVec.add_assoc] using h

theorem fieldsAfter (v : Valid q) (fit : ShellEvent.Fits (action q))
    (m : Memory) (s : State) :
    Memory.read64 (publish s q m) (out s+8) = Memory.read64 m (out s+8) ∧
    Memory.read64 (publish s q m) (out s+16) = word (q.used+32) := by
  let m1 := Memory.write64 m (out s+16) (word (q.used+32))
  let p := ShellEvent.dest (out s) (action q)
  let m2 := Memory.write64 m1 (p+word 0) 32
  let m3 := Memory.write64 m2 (p+8) 12
  let m4 := Memory.write64 m3 (p+16) 0
  have first := readDisjoint (a:=out s) (m:=m) 8 16 (by decide) (by decide) (by decide) (word (q.used+32))
  have second := readWordWrite m (out s+16) (word (q.used+32))
  have h (k : Nat) (hk : k+8 ≤ 24) :
      Memory.read64 (publish s q m) (out s+word k) = Memory.read64 m1 (out s+word k) := by
    have a := holdBody (s:=s) (m:=m1) v fit k hk 0 (by decide) 32
    have b := holdBody (s:=s) (m:=m2) v fit k hk 8 (by decide) 12
    have c := holdBody (s:=s) (m:=m3) v fit k hk 16 (by decide) 0
    have d := holdBody (s:=s) (m:=m4) v fit k hk 24 (by decide) 0
    exact d.trans (c.trans (b.trans a))
  exact ⟨(h 8 (by decide)).trans first,(h 16 (by decide)).trans second⟩

theorem holdReason (e : CallBoundary b s q)
    (i : Nat) (hi : i+8 ≤ q.capacity) (x : Word) :
    Memory.read64 (Memory.write64 m (out s+word i) x) (frame s+40) = Memory.read64 m (frame s+40) := by
  have st : Stable (Contains (out s) q.capacity) m (Memory.write64 m (out s+word i) x) :=
    (Stable.refl _ _).word (p:=out s+word i) (v:=x) (fun _ h => subrange i hi h)
  apply st.read64
  intro j hj hx
  exact (e.actionSeparate _ hx).1 (frameWord s 40 (by decide) ⟨⟨j,hj⟩,rfl⟩)

theorem holdReport (e : CallBoundary b s q) (fit : ShellEvent.Fits (action q))
    (i : Nat) (hi : i+8 ≤ 32) (x : Word) :
    Memory.read64 (Memory.write64 m (ShellEvent.dest (out s) (action q)+word i) x) (frame s+40) = Memory.read64 m (frame s+40) := by
  obtain ⟨_,bound,_⟩ := actionSpan e.valid fit
  have h := holdReason (m:=m) e (q.offset+q.used + i) (by omega) x
  simpa only [ShellEvent.dest,ShellEvent.Request.cursor,action,word,BitVec.ofNat_add,BitVec.add_assoc] using h

theorem reasonAfter (e : CallBoundary b s q) (fit : ShellEvent.Fits (action q)) :
    Memory.read64 (reserved b s q m) (frame s+40) = Memory.read64 m (frame s+40) := by
  rw [publishEq fit]
  let m0 := notice s m
  let m1 := Memory.write64 m0 (out s+16) (word (q.used+32))
  let p := ShellEvent.dest (out s) (action q)
  let m2 := Memory.write64 m1 (p+word 0) 32
  let m3 := Memory.write64 m2 (p+8) 12
  let m4 := Memory.write64 m3 (p+16) 0
  obtain ⟨head,bound,_⟩ := actionSpan e.valid fit
  have held : Memory.read64 m0 (frame s+40) = Memory.read64 m (frame s+40) := by
    have h1 : Memory.read64 m (frame s+40) = Memory.read64 m (frame s+40) := rfl
    have h2 := (readDisjoint (a:=frame s) (m:=m) 40 72 (by decide) (by decide) (by decide) (32)).trans h1
    have h3 := (readDisjoint (a:=frame s) (m:=(Memory.write64 m (frame s+72) (32))) 40 80 (by decide) (by decide) (by decide) (12)).trans h2
    exact h3
  have initial := holdReason (m:=m0) e 16 (by omega) (word (q.used+32))
  have a := holdReport (m:=m1) e fit 0 (by decide) 32
  have b := holdReport (m:=m2) e fit 8 (by decide) 12
  have c := holdReport (m:=m3) e fit 16 (by decide) 0
  have d := holdReport (m:=m4) e fit 24 (by decide) 0
  exact d.trans (c.trans (b.trans (a.trans (initial.trans held))))

end Libp2p.OnOpenStream.ARM64
