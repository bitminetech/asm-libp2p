import Models.ShellCloseARM64WindowsWalk
import Proofs.ShellCloseARM64WindowsTrack
namespace Libp2p.ShellClose.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


theorem sizeOfSlots (get : Word → Word) (d : Word) (k : Nat) (p : Word) :
    (sockets get d k p).length = k := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => simp [sockets,ih]

theorem asWord (n : Nat) (lim : n ≤ 65536) : word n = 21 ↔ n = 21 := by
  constructor
  · intro eq
    have := congrArg BitVec.toNat eq
    simp [word] at this
    omega
  · rintro rfl
    rfl

theorem visit {n : Nat} {p d : Word} {old : Memory}
    (e : Boundary b s) (h : Good s old m) (limit : n+1 ≤ 65536)
    (span : Span (context s) (size s).toNat p d (n+1))
    (state : StateAt b s 32 m v) (cur : cursor (n+1) p d v) :
    ∃ u, Single b v (examine b d p (n+1)) u ∧
      StateAt b s 76 (invalidate store d m p) u ∧
      cursor (n+1) (advance p d (n+1)) d u ∧ u.readReg64 .x0 = m.read64 p ∧
      Good s (invalidate store d old p) (invalidate store d m p) := by
  unfold examine advance
  by_cases linear : d = 0
  · rw [if_pos linear, if_pos linear]
    by_cases gap : n+1 = 21
    · rw [if_pos gap,if_pos gap]
      exact gapStep e h state cur span.head linear ((asWord _ limit).mpr gap)
    · rw [if_neg gap,if_neg gap]
      exact flatStep e h state cur span.head linear (mt (asWord _ limit).mp gap)
  · rw [if_neg linear,if_neg linear]
    exact recordStep e h state cur span.head linear (span.state linear)

def After (b : Word) (s : State) (d : Word) (old : Memory) (post : State → Prop) :=
  ∀ u m lo, StateAt b s 120 m u → u.readReg64 (.gpr 4) = d → Good s old m →
    Track s lo old → (d = 0 → lo = 264) → post u

theorem walk {d : Word} {post : State → Prop} (e : Boundary b s) (count : Nat)
    (p : Word) (old m : Memory) (x : State)
    (span : Span (context s) (size s).toNat p d count)
    (limit : count ≤ 65536)
    (track : Track s (index (context s) p) old)
    (g : Good s old m)
    (state : StateAt b s (if count = 0 then 120 else 32) m x)
    (cur : cursor count p d x)
    (finish : After b s d (clear store d count old p) post) :
    Walk b s post (itinerary b d (sockets (s.mem.read64) d count p) p) x := by
  induction count generalizing p old m x with
  | zero =>
    apply finish x m (index (context s) p) state cur.2.2 g track
    intro hd
    rw [Span,if_pos hd] at span
    rw [span.2.2]
    exact index_eq _ 264 (by decide)
  | succ count ih =>
    obtain ⟨head,tail⟩ := track.next span
    have desc := (readAgree e g span.head).trans head
    obtain ⟨v,first,vs,vc,fd,next⟩ := visit e g limit span state cur
    obtain ⟨y,second,ys,yc,send⟩ := checkStep e next vs vc _ (fd.trans desc)
    rw [sockets,itinerary,sizeOfSlots,Walk]
    refine ⟨y,singleAppend first second,?_⟩
    split
    · rename_i empty
      rw [if_pos empty] at ys
      obtain ⟨z,tick,zs,zc⟩ := tickStep e next ys yc limit
      exact ⟨z,tick,ih _ _ _ _ span.tail (by omega) tail next zs zc finish⟩
    · rename_i live
      rw [if_neg live] at ys
      obtain ⟨u,go,atCall⟩ := sendStep e next ys yc send
      refine ⟨u,go,ready e next live atCall,?_⟩
      intro v reply
      obtain ⟨back,valid,cache⟩ := completed next atCall reply
      obtain ⟨q,resume,qs,qc⟩ := reload e valid back cache
      obtain ⟨z,tick,zs,zc⟩ := tickStep e valid qs qc limit
      exact ⟨z,singleAppend resume tick,ih _ _ _ _ span.tail (by omega) tail valid zs zc finish⟩

end Libp2p.ShellClose.ARM64.Windows
