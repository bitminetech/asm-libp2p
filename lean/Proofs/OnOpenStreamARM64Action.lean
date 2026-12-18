import Proofs.OnOpenStreamARM64HeapMemory
namespace Libp2p.OnOpenStream.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

theorem actionSpan (v : Valid q) (fit : ShellEvent.Fits (action q)) :
    24 ≤ q.offset ∧ q.offset+q.used+32 ≤ q.capacity ∧ q.capacity < 2^64 := by
  have f : 32 ≤ q.capacity - (q.offset+q.used) := fit
  exact ⟨v.actions.header,by omega,v.actions.sizeFits⟩

theorem actionFoot (v : Valid q) (fit : ShellEvent.Fits (action q)) (i : Nat) (hi : i+8 ≤ 32)
    {x : Word} (g : Contains (ShellEvent.dest (out s) (action q)+word i) 8 x) :
    Contains (out s) q.capacity x := by
  obtain ⟨_,bound,_⟩ := actionSpan v fit
  apply subrange (n:=8) (q.offset+q.used + i) (by omega)
  simpa only [ShellEvent.dest,ShellEvent.Request.cursor,action,word,BitVec.ofNat_add,BitVec.add_assoc] using g

theorem actionStore (v : Valid q) (fit : ShellEvent.Fits (action q))
    (st : Stable (Rest s q) (spilled s) m) (i : Nat) (hi : i+8 ≤ 32) (value : Word) :
    Stable (Rest s q) (spilled s) (Memory.write64 m (ShellEvent.dest (out s) (action q)+word i) value) :=
  st.word (p:=ShellEvent.dest (out s) (action q)+word i) (v:=value) (fun _ h =>
    .inr (.inr (.inl (actionFoot v fit i hi h))))

theorem actionGrant (e : CallBoundary b s q) (fit : ShellEvent.Fits (action q))
    (i : Nat) (hi : i+8 ≤ 32) :
    s.mem.canWrite (ShellEvent.dest (out s) (action q)+word i) 8 = true := by
  obtain ⟨_,bound,_⟩ := actionSpan e.valid fit
  have g := (e.actionAccess (q.offset+q.used + i) (by omega)).2
  simpa only [ShellEvent.dest,ShellEvent.Request.cursor,action,word,BitVec.ofNat_add,BitVec.add_assoc] using g

theorem noticeSafe (_b : Word) (st : Stable (Rest s q) (spilled s) m) :
    Stable (Rest s q) (spilled s) (notice s m) := by
  have h := packet (packet st 32 32 (by decide)) 12 40 (by decide)
  exact h

theorem updatedSafe (e : CallBoundary b s q) (fit : ShellEvent.Fits (action q))
    (st : Stable (Rest s q) (spilled s) m) :
    Stable (Rest s q) (spilled s) (Memory.write64 m (out s+16) (word (q.used+32))) := by
  obtain ⟨head,bound,_⟩ := actionSpan e.valid fit
  exact st.word (p:=out s+16) (v:=word (q.used+32)) (fun _ g =>
    .inr (.inr (.inl (subrange 16 (by omega) g))))

def publish (s : State) (q : Request) (m : Memory) :=
  let p := ShellEvent.dest (out s) (action q)
  let m := Memory.write64 m (out s+16) (word (q.used+32))
  let m := Memory.write64 m (p+word 0) 32
  let m := Memory.write64 m (p+8) 12
  let m := Memory.write64 m (p+16) 0
  Memory.write64 m (p+24) 0

theorem publishEq (fit : ShellEvent.Fits (action q)) :
    reserved b s q m = publish s q (notice s m) := by
  unfold reserved ActionReserve.appendRecord ShellEvent.appendRecord
  rw [if_pos fit]
  unfold ShellEvent.newCount
  rw [if_pos fit]
  simp only [publish,word,BitVec.ofNat_eq_ofNat,BitVec.add_zero,ShellEvent.fill,ShellEvent.displacement,ShellEvent.record,action,ShellEvent.Request.length,Nat.reduceAdd,Nat.reduceMul]

theorem reservedSafe (e : CallBoundary b s q) (st : Stable (Rest s q) (spilled s) m) :
    Stable (Rest s q) (spilled s) (reserved b s q m) := by
  have h := noticeSafe b st
  by_cases fit : ShellEvent.Fits (action q)
  · rw [publishEq fit]
    have c := updatedSafe e fit h
    have a := actionStore e.valid fit c 0 (by decide) 32
    have k := actionStore e.valid fit a 8 (by decide) 12
    have x := actionStore e.valid fit k 16 (by decide) 0
    exact actionStore e.valid fit x 24 (by decide) 0
  · unfold reserved ActionReserve.appendRecord ShellEvent.appendRecord
    rw [if_neg fit]
    exact h

end Libp2p.OnOpenStream.ARM64
