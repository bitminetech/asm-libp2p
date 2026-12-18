import Proofs.QOpenedX86_64PathInspect
import Proofs.QOpenedX86_64PathWire
import Proofs.QOpenedX86_64PathAccept
import Proofs.HeapAllocX86_64Memory
import Proofs.QOpenedX86_64Tail
namespace Libp2p.QOpened.X86_64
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

theorem remoteUnwanted (e : Boundary r b s q) (tag : q.tag = 0) (why : decision q = unwanted q)
    (d : Live s t (b+326)) (m : t.mem = resolved b s q) : Completes r b s q t (unwantedRoute q) := by
  have h : pending b s q = resolved b s q := by
    unfold pending initial
    rw [if_pos tag,why]
    unfold unwanted
    split <;> rfl
  apply doUnwanted e (.inl why) d
  · rw [h,m]
  · rw [h]; exact resolvedSafe b s q
  · rw [h]; exact resolvedLater b s q

theorem remoteComplete (e : Boundary r b s q) (tag : q.tag = 0)
    (d : Live s t (b+227)) (m : t.mem = saved s q)
    (x : arg t = ptr s) (y : ptr t = arg s) : Completes r b s q t (inboundRoute q) := by
  obtain ⟨u,w,v,part,call,found,l,mem,h⟩ := resolveConn e tag d m x y
  unfold inboundRoute
  apply code part
  apply prepend call
  apply code found
  by_cases nz : inbound q = 0
  · rw [if_pos nz] at l ⊢
    exact remoteUnwanted e tag (by rw [decision,if_pos tag,if_pos nz]) l mem
  rw [if_neg nz] at l ⊢
  have safe := resolvedSafe b s q
  have hi := (inboundRange e.valid nz).2
  have val := earlyRead e (resolvedEarly b s q) (inbound q).toNat (by omega)
  simp only [word,BitVec.ofNat_toNat] at val
  obtain ⟨a,p1,l1,m1,x1⟩ := stepInspect e l mem safe nz (val.trans (e.fields.phase nz)) h
  unfold inspectRoute
  apply code p1
  by_cases wrong : phase q ≠ 6
  · rw [if_neg wrong] at l1
    rw [if_pos wrong]
    exact remoteUnwanted e tag (by rw [decision,if_pos tag,if_neg nz,if_pos wrong]) l1 m1
  rw [if_neg wrong]
  rw [if_pos (Classical.byContradiction wrong)] at l1
  obtain ⟨c,p2,l2,m2,x2,j⟩ := stepWire e l1 m1 safe (laterWire e (resolvedLater b s q)) x1
  unfold wireRoute
  apply code p2
  have why : decision q = if q.wire = 0 then .ignore else .create := by
    rw [decision,if_pos tag,if_neg nz,if_neg wrong]
  by_cases zero : q.wire = 0
  · rw [if_pos zero] at l2 why ⊢
    apply done e l2 _ (m2.symm ▸ safe)
    rw [m2,result,reference,why,initial,if_pos tag]
  rw [if_neg zero] at l2 why ⊢
  obtain ⟨g,y,f,p3,child,p4,l3,m3,_,st⟩ := allocate e why l2 m2 x2 j
  have pend : pending b s q = createStream b s (resolved b s q) q.create := by
    rw [pending,if_pos why,initial,if_pos tag]
  rw [← pend] at st m3
  unfold createRoute
  apply code p3
  apply prepend child
  apply code p4
  by_cases fail : allocated q = 0
  · rw [if_pos fail] at l3 ⊢
    apply doUnwanted e (.inr ⟨why,fail⟩) l3 m3 st
    rw [pend]
    exact failedLater b s why e.valid fail
  rw [if_neg fail] at l3 ⊢
  obtain ⟨k,acc,l4,m4⟩ := stepAccept e l3 m3 st
  exact code acc (doBind e (.inr ⟨why,fail⟩) l4 m4 st)

end Libp2p.QOpened.X86_64
