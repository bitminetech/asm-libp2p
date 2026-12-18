import Proofs.HeapAllocX86_64Memory
import Proofs.OnOpenStreamX86_64HeapMemory
namespace Libp2p.OnOpenStream.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

theorem actionSpan (v : Valid q) (fit : ShellEvent.Fits (action q)) :
    24 ≤ q.offset ∧ q.offset+q.used+32 ≤ q.capacity ∧ q.capacity < 2^64 := by
  have f : 32 ≤ q.capacity - (q.offset+q.used) := fit
  exact ⟨v.actions.header,by omega,v.actions.sizeFits⟩

theorem actionFoot (v : Valid q) (fit : ShellEvent.Fits (action q)) (i : Nat) (hi : i+8 ≤ 32)
    {x : Word} (g : Region (ShellEvent.dest (out s) (action q)+word i) 8 x) :
    Region (out s) q.capacity x := by
  obtain ⟨_,bound,_⟩ := actionSpan v fit
  apply sub (n:=8) (q.offset+q.used + i) (by omega)
  simpa only [ShellEvent.dest,ShellEvent.Request.cursor,action,word,BitVec.ofNat_add,BitVec.add_assoc] using g

theorem actionStore (v : Valid q) (fit : ShellEvent.Fits (action q))
    (st : Stable (Rest s q) (spilled s) m) (i : Nat) (hi : i+8 ≤ 32) (value : Word) :
    Stable (Rest s q) (spilled s) (write m (ShellEvent.dest (out s) (action q)+word i) value) :=
  wrote st (p:=ShellEvent.dest (out s) (action q)+word i) (v:=value) (fun _ h =>
    .inr (.inr (.inr (.inl (actionFoot v fit i hi h)))))

theorem actionGrant (e : Boundary r b s q) (fit : ShellEvent.Fits (action q))
    (i : Nat) (hi : i+8 ≤ 32) :
    r.write (ShellEvent.dest (out s) (action q)+word i) 8 := by
  obtain ⟨_,bound,_⟩ := actionSpan e.valid fit
  have g := (e.actionAccess (q.offset+q.used + i) (by omega)).2
  simpa only [ShellEvent.dest,ShellEvent.Request.cursor,action,word,BitVec.ofNat_add,BitVec.add_assoc] using g

theorem noticeSafe (b : Word) (st : Stable (Rest s q) (spilled s) m) :
    Stable (Rest s q) (spilled s) (write (notice s m) (link s) (b+389)) := by
  have h := packet (packet st 32 32 (by decide)) 12 40 (by decide)
  exact linkRest h (b+389)

theorem updatedSafe (e : Boundary r b s q) (fit : ShellEvent.Fits (action q))
    (st : Stable (Rest s q) (spilled s) m) :
    Stable (Rest s q) (spilled s) (write m (out s+16) (word (q.used+32))) := by
  obtain ⟨head,bound,_⟩ := actionSpan e.valid fit
  exact wrote st (p:=out s+16) (v:=word (q.used+32)) (fun _ g =>
    .inr (.inr (.inr (.inl (sub 16 (by omega) g)))))

def publish (s : Cpu) (q : Request) (m : Mem) :=
  let p := ShellEvent.dest (out s) (action q)
  let m := write m (out s+16) (word (q.used+32))
  let m := write m (p+word 0) 32
  let m := write m (p+8) 12
  let m := write m (p+16) 0
  write m (p+24) 0

theorem publishEq (fit : ShellEvent.Fits (action q)) :
    reserved b s q m = publish s q (write (notice s m) (link s) (b+389)) := by
  unfold reserved ActionReserve.appendRecord ShellEvent.appendRecord
  rw [if_pos fit]
  unfold ShellEvent.newCount
  rw [if_pos fit]
  simp only [publish,word,BitVec.ofNat_eq_ofNat,BitVec.add_zero,ShellEvent.fill,ShellEvent.displacement,ShellEvent.record,action,ShellEvent.Request.length,Nat.reduceAdd,Nat.reduceMul]

theorem reservedSafe (e : Boundary r b s q) (st : Stable (Rest s q) (spilled s) m) :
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

end Libp2p.OnOpenStream.X86_64
