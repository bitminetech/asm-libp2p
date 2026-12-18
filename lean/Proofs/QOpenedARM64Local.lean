import Proofs.QOpenedARM64Search
import Proofs.QOpenedARM64PathWaiting
import Proofs.QOpenedARM64PathTransport
import Proofs.QOpenedARM64PathMatchConn
import Proofs.QOpenedARM64PathKind
import Proofs.QOpenedARM64Tail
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

theorem localUnwanted (e : CallBoundary b s q) (tag : q.tag ≠ 0) (why : decision q = unwanted q)
    (d : Live s t (b+264)) (m : t.mem = looked b s q) : Completes b s q t (unwantedRoute q) := by
  have h : pending b s q = looked b s q := by
    unfold pending initial
    rw [if_neg tag,why]
    unfold unwanted
    split <;> rfl
  apply doUnwanted e (.inl why) d
  · rw [h,m]
  · rw [h]; exact lookedSafe b s q
  · rw [h]; exact lookedLater b s q

theorem localFields (e : CallBoundary b s q) (nz : localSlot q ≠ 0) :
    Memory.read64 (looked b s q) (ptr s+localSlot q+16) = q.existing ∧
    Memory.read64 (looked b s q) (ptr s+localSlot q+8) = word q.owner ∧
    Memory.read64 (looked b s q) (ptr s+1296) = word q.lookup.geometry.start ∧
    Memory.read64 (looked b s q) (ptr s+ownerOffset q+8) = q.flags ∧
    Memory.read64 (looked b s q) (ptr s+ownerOffset q+1664) = q.transport := by
  have hp := (localSlotRange e.valid nz).2
  have hc := (ownerRange e.valid nz).2
  have atOff (off : Word) (j : Nat) (hi : off.toNat+j+8 ≤ q.extent) :
      Memory.read64 (looked b s q) (ptr s+off+word j) = Memory.read64 s.mem (ptr s+off+word j) := by
    simpa only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_assoc] using
      earlyRead e (afterSearch b s q) (off.toNat+j) hi
  exact ⟨(atOff (localSlot q) 16 (by omega)).trans (e.fields.existing nz),
    (atOff (localSlot q) 8 (by omega)).trans (e.fields.owner nz),
    (earlyRead e (afterSearch b s q) 1296 (by omega)).trans e.fields.connections,
    (atOff (ownerOffset q) 8 (by omega)).trans (e.fields.flags nz),
    (atOff (ownerOffset q) 1664 (by omega)).trans (e.fields.transport nz)⟩

theorem localComplete (e : CallBoundary b s q) (tag : q.tag ≠ 0)
    (d : Live s t (b+48)) (m : t.mem = saved s q)
    (x : arg t = ptr s) (y : t.readReg64 .x3 = q.tag) : Completes b s q t (localRoute q) := by
  obtain ⟨u,w,v,part,call,check,l,mem,h⟩ := search e tag d m x y
  unfold localRoute
  apply code part
  apply prepend call
  apply code check
  by_cases nz : localSlot q = 0
  · rw [if_pos nz] at l ⊢
    exact localUnwanted e tag (by rw [decision,if_neg tag,if_pos nz]) l mem
  rw [if_neg nz] at l ⊢
  have safe := lookedSafe b s q
  obtain ⟨ex,ow,base,fl,tr⟩ := localFields e nz
  obtain ⟨a,p1,l1,m1,x1,h1⟩ := stepWaiting e l mem safe nz ex h
  unfold waitingRoute
  apply code p1
  by_cases wait : q.existing ≠ 0
  · rw [if_neg wait] at l1
    rw [if_pos wait]
    exact localUnwanted e tag (by rw [decision,if_neg tag,if_neg nz,if_pos wait]) l1 m1
  rw [if_neg wait]
  rw [if_pos (Classical.byContradiction wait)] at l1
  obtain ⟨c,p2,l2,m2,x2,h2⟩ := stepTransport e l1 m1 safe nz ow base fl x1 h1
  unfold transportRoute
  apply code p2
  by_cases flags : q.flags &&& 1024 = 0
  · rw [if_pos flags] at l2 ⊢
    exact localUnwanted e tag (by rw [decision,if_neg tag,if_neg nz,if_neg wait,if_pos flags]) l2 m2
  rw [if_neg flags] at l2 ⊢
  obtain ⟨f,p3,l3,m3,x3⟩ := stepMatchConn e l2 m2 safe nz tr x2 h2
  unfold matchRoute
  apply code p3
  by_cases different : q.transport ≠ q.connection
  · rw [if_neg different] at l3
    rw [if_pos different]
    apply localUnwanted e tag _ l3 m3
    rw [decision,if_neg tag,if_neg nz,if_neg wait,if_neg flags,if_pos different]
  rw [if_neg different]
  rw [if_pos (Classical.byContradiction different)] at l3
  obtain ⟨g,p4,l4,m4,x4,_⟩ := stepKind e l3 m3 safe (laterWire e (lookedLater b s q)) x3
  unfold kindRoute
  apply code p4
  have why : decision q = if q.wire = 0 then .abort else .bind := by
    rw [decision,if_neg tag,if_neg nz,if_neg wait,if_neg flags,if_neg different]
  by_cases zero : q.wire = 0
  · rw [if_pos zero] at l4 why ⊢
    exact doCancel e tag why l4 m4 x4
  rw [if_neg zero] at l4 why ⊢
  have pend : pending b s q = looked b s q := by
    rw [pending,why,initial,if_neg tag]; rfl
  apply doBind e (.inl why) l4 <;> rw [pend]
  · exact m4
  · exact safe

end Libp2p.QOpened.ARM64
