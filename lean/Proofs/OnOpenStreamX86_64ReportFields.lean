import Proofs.HeapAllocX86_64Memory
import Proofs.OnOpenStreamX86_64Action
namespace Libp2p.OnOpenStream.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

theorem holdBody (v : Valid q) (fit : ShellEvent.Fits (action q))
    (k : Nat) (hk : k+8 ≤ 24) (j : Nat) (hj : j+8 ≤ 32) (x : Word) :
    read (write m (ShellEvent.dest (out s) (action q)+word j) x) (out s+word k) =
      read m (out s+word k) := by
  obtain ⟨head,bound,size⟩ := actionSpan v fit
  have h := readDisjoint (a:=out s) (m:=m) k (q.offset+q.used + j) (by omega) (by omega) (by omega) x
  simpa only [ShellEvent.dest,ShellEvent.Request.cursor,action,word,BitVec.ofNat_add,BitVec.add_assoc] using h

theorem fieldsAfter (v : Valid q) (fit : ShellEvent.Fits (action q))
    (m : Mem) (s : Cpu) :
    read (publish s q m) (out s+8) = read m (out s+8) ∧
    read (publish s q m) (out s+16) = word (q.used+32) := by
  let m1 := write m (out s+16) (word (q.used+32))
  let p := ShellEvent.dest (out s) (action q)
  let m2 := write m1 (p+word 0) 32
  let m3 := write m2 (p+8) 12
  let m4 := write m3 (p+16) 0
  have first := readDisjoint (a:=out s) (m:=m) 8 16 (by decide) (by decide) (by decide) (word (q.used+32))
  have second := stored m (out s+16) (word (q.used+32))
  have h (k : Nat) (hk : k+8 ≤ 24) :
      read (publish s q m) (out s+word k) = read m1 (out s+word k) := by
    have a := holdBody (s:=s) (m:=m1) v fit k hk 0 (by decide) 32
    have b := holdBody (s:=s) (m:=m2) v fit k hk 8 (by decide) 12
    have c := holdBody (s:=s) (m:=m3) v fit k hk 16 (by decide) 0
    have d := holdBody (s:=s) (m:=m4) v fit k hk 24 (by decide) 0
    exact d.trans (c.trans (b.trans a))
  exact ⟨(h 8 (by decide)).trans first,(h 16 (by decide)).trans second⟩

theorem holdReason (e : Boundary r b s q)
    (i : Nat) (hi : i+8 ≤ q.capacity) (x : Word) :
    read (write m (out s+word i) x) (frame s+56) = read m (frame s+56) := by
  have st : Stable (Region (out s) q.capacity) m (write m (out s+word i) x) :=
    wrote (self _ _) (p:=out s+word i) (v:=x) (fun _ h => sub i hi h)
  exact st.read (fun _ hx ha => (e.actionSeparate _ ha).1 (.inl (sub 56 (by decide) hx)))

theorem holdReport (e : Boundary r b s q) (fit : ShellEvent.Fits (action q))
    (i : Nat) (hi : i+8 ≤ 32) (x : Word) :
    read (write m (ShellEvent.dest (out s) (action q)+word i) x) (frame s+56) = read m (frame s+56) := by
  obtain ⟨_,bound,_⟩ := actionSpan e.valid fit
  have h := holdReason (m:=m) e (q.offset+q.used + i) (by omega) x
  simpa only [ShellEvent.dest,ShellEvent.Request.cursor,action,word,BitVec.ofNat_add,BitVec.add_assoc] using h

theorem reasonAfter (e : Boundary r b s q) (fit : ShellEvent.Fits (action q)) :
    read (reserved b s q m) (frame s+56) = read m (frame s+56) := by
  rw [publishEq fit]
  let m0 := write (notice s m) (link s) (b+389)
  let m1 := write m0 (out s+16) (word (q.used+32))
  let p := ShellEvent.dest (out s) (action q)
  let m2 := write m1 (p+word 0) 32
  let m3 := write m2 (p+8) 12
  let m4 := write m3 (p+16) 0
  obtain ⟨head,bound,_⟩ := actionSpan e.valid fit
  have held : read m0 (frame s+56) = read m (frame s+56) := by
    have h0 := readLink (m:=(write (write m (frame s+88) (32)) (frame s+96) (12))) e 56 (by decide) (b+389)
    have h1 : read m (frame s+56) = read m (frame s+56) := rfl
    have h2 := (readDisjoint (a:=frame s) (m:=m) 56 88 (by decide) (by decide) (by decide) (32)).trans h1
    have h3 := (readDisjoint (a:=frame s) (m:=(write m (frame s+88) (32))) 56 96 (by decide) (by decide) (by decide) (12)).trans h2
    exact h0.trans h3
  have initial := holdReason (m:=m0) e 16 (by omega) (word (q.used+32))
  have a := holdReport (m:=m1) e fit 0 (by decide) 32
  have b := holdReport (m:=m2) e fit 8 (by decide) 12
  have c := holdReport (m:=m3) e fit 16 (by decide) 0
  have d := holdReport (m:=m4) e fit 24 (by decide) 0
  exact d.trans (c.trans (b.trans (a.trans (initial.trans held))))

end Libp2p.OnOpenStream.X86_64
