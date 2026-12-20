import UpstreamSHA.Proofs.X86_64.Memory64
import Proofs.MplexFrameBuffers
import Models.MplexFrameX86_64Entry
import Proofs.MplexFrameX86_64Segments
import Proofs.PeerEvictX86_64Memory

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)
variable {rights : Rights}

variable {c : Call} {s t u : Cpu} {m n : Mem} {x y v : Word}
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

def view (m : Mem) := byteView m

theorem readView (m : Mem) (x : Word) : peek m x = (view m).read64 x :=
  byteView_read64 _ _

theorem writeView (m : Mem) (x v : Word) : view (poke m x v) = (view m).write64 x v :=
  byteView_write64 _ _ _

theorem Same.refl (c : Call) (s : Cpu) : Same c s s.mem :=
  fun _ _ => rfl

theorem loaded (e : Boundary rights c s) (h : Same c s m) :
    ImageLoaded c.base m := by
  have hi : ImageLoaded c.base s.mem := e.code
  unfold ImageLoaded
  rw [← hi]
  apply List.map_congr_left
  intro j hj
  exact congrArg UInt8.ofBitVec (h _ fun hz => (e.apart _ hz).1 ⟨j,List.mem_range.mp hj,rfl⟩)

theorem slotOwned (e : Boundary rights c s) (w : c.writable x) : ∀ b, covers x 8 b → c.owned b := by
  intro b hb
  rcases w with w|w
  · exact .inl (e.slot _ w _ hb)
  · exact .inr (Args.edit e.geometry w hb)

theorem Same.writeAt (e : Boundary rights c s) (h : Same c s m)
    (w : c.writable x) (v : Word) : Same c s (poke m x v) := by
  exact PeerEvict.X86_64.Stable.word (P := c.owned) (p := x) (v := v) h (slotOwned e w)

theorem localUntouched (e : Boundary rights c s) (m : Mem) (w : c.localWord x) (v : Word) :
    Untouched c.a (view m) (view (poke m x v)) := by
  rw [writeView]
  exact fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ w _ hx) hy)

theorem localOther (e : Boundary rights c s) (m : Mem) (x y v : Word)
    (w : c.localWord x) (k : c.localWord y) (ne : x ≠ y) : peek (poke m x v) y = peek m y := by
  rw [readView,readView,writeView]
  exact (keepStore _ _ (e.isolated _ w _ k ne).flip).whole

theorem localData (e : Boundary rights c s) (m : Mem) (x y v : Word)
    (w : ∀ b, covers x 8 b → c.a.writes b) (k : c.localWord y) : peek (poke m x v) y = peek m y := by
  rw [readView,readView,writeView]
  exact (keepStore _ _ (fun z hx hy =>
    e.stackApart z (e.slot _ k z hy) (Args.writesData (w z hx)))).whole

theorem localRead (m : Mem) (x v : Word) : peek (poke m x v) x = v := by
  rw [readView,writeView]
  exact RandomBlock.store_load _ _ _

end Libp2p.MplexFrame.X86_64
