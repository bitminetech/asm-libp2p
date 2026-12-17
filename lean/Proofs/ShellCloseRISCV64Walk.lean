import Proofs.ShellCloseRISCV64Native
namespace Libp2p.ShellClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

def After (p : Placement) (s : Machine) (base : Address) (state : Args) (stop d : Address)
    (old : Machine) (post : Continue) :=
  ∀ y tr u lo, Prefix p base stop state y tr u → Live p s base u 31 →
    u.regs.get? .x2 = some state.frame → u.regs.get? .x14 = some d →
    Good p s state stop old u → Track p s state lo old → (d = 0 → lo = 264) → post y tr

theorem sizeOfSlots (get : Word → Word) (d : Word) (k : Nat) (a : Word) :
    (sockets get d k a).length = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [sockets,ih]

theorem walk {d : Word} {post : Continue} (b : Boundary p s base state stop) (count : Nat)
    (a : Word) (m x y : Machine) (tr : List Observation)
    (aligned : a.toNat%8 = 0) (inc : d.toNat%8 = 0)
    (span : ShellClose.Span state.ctx state.size.toNat a d count)
    (limit : count ≤ 65536) (track : Track p s state (index state.ctx a) m)
    (g : Good p s state stop m x) (run : Prefix p base stop state y tr x)
    (live : Live p s base x (if count = 0 then 31 else 8))
    (cur : Cursor state x a d count)
    (finish : After p s base state stop d (clear (store p) d count m a) post) :
    Walk p base state stop post (itinerary base d (sockets (readAt p s) d count a) a) y tr := by
  induction count generalizing a m x y tr with
  | zero =>
    apply finish y tr x (index state.ctx a) run live cur.1 cur.2.2.2 g track
    intro hd
    rw [ShellClose.Span,if_pos hd] at span
    rw [span.2.2]
    exact index_eq _ 264 (by decide)
  | succ count ih =>
    obtain ⟨head,tail⟩ := trackNext b aligned track span
    have desc := (readAgree b g span.head).trans head
    obtain ⟨v,first,vs,vc,next,fd⟩ := visit b live cur limit aligned span g desc
    obtain ⟨u,second,us,uc,val,valid⟩ := examineSlot b vs vc fd next
    have scan := run.append (first.append second)
    have align : (advance a d (count+1)).toNat % 8 = 0 := by
      unfold advance
      split
      · split <;> simp [BitVec.toNat_add] <;> omega
      · simp [BitVec.toNat_add]
        omega
    rw [sockets,itinerary,sizeOfSlots,Walk]
    dsimp only
    split
    · rename_i empty
      rw [if_pos empty] at us
      obtain ⟨z,tick,zs,zc,ok⟩ := decrement b us uc limit valid
      exact ih _ _ _ _ _ align span.tail (by omega) tail ok (scan.append tick) zs zc finish
    · rename_i active
      rw [if_neg active] at us
      obtain ⟨w,os,ready,resume⟩ := closeSocket b us uc val valid active scan
      refine ⟨w,os,ready,?_⟩
      intro q reply
      obtain ⟨x,back,xs,xc,safe⟩ := resume q reply
      obtain ⟨z,tick,zs,zc,ok⟩ := decrement b xs xc limit safe
      exact ih _ _ _ _ _ align span.tail (by omega) tail ok (back.append tick) zs zc finish

end Libp2p.ShellClose.RISCV64
