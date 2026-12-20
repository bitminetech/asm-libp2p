import UpstreamSHA.Proofs.X86_64.Memory64
import Proofs.PeerScoreGeometry
import Models.PeerScoreX86_64Entry
import Proofs.PeerScoreX86_64Segments
import Proofs.PeerEvictX86_64Memory

namespace Libp2p.PeerScore.X86_64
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
  · exact .inr (w ▸ hb)

theorem Same.writeAt (e : Boundary rights c s) (h : Same c s m)
    (w : c.writable x) (v : Word) : Same c s (poke m x v) := by
  exact PeerEvict.X86_64.Stable.word (P := c.owned) (p := x) (v := v) h (slotOwned e w)

theorem savedWord (e : Boundary rights c s) (m : Mem) (x y v : Word)
    (w : c.localWord x) (k : c.localWord y) (ne : x ≠ y) :
    peek (poke m x v) y = peek m y := by
  have h := PeerEvict.X86_64.Stable.word (P := covers x 8) (m := m)
    (n := m) (p := x) (v := v) (fun _ _ => rfl) (fun _ h => h)
  exact h.read (fun b hb hx => e.isolated _ w _ k ne b hb hx)

theorem localRead (m : Mem) (x v : Word) : peek (poke m x v) x = v := by
  exact PeerEvict.X86_64.readStored _ _ _

theorem Call.localAt (c : Call) (k : Nat) (h : k < 152) (a : k % 8 = 0) :
    c.localWord (c.frame+word k) := ⟨k,h,a,rfl⟩

theorem Boundary.free (e : Boundary rights c s) {a : Word} {k : Nat} (rd : c.a.readable a k)
    (b : Word) (hb : covers a k b) : ¬c.owned b := by
  have h := (e.geometry.spanRead rd).2 _ hb
  rintro (stack|out)
  · exact e.stackApart _ stack h
  rcases rd with ⟨i,sz,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨j,less,rfl⟩ := hb
    exact e.geometry.stateApart _ out ⟨i+j,by omega,by simp only [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  · exact e.geometry.timeApart _ out hb

theorem Same.wordAt (h : Same c s m) (e : Boundary rights c s) (rd : c.a.readable x 8) :
    read m x = read s.mem x :=
  PeerEvict.X86_64.Stable.read h (e.free rd)

theorem Same.phaseAt (h : Same c s m) (e : Boundary rights c s) (rd : c.a.readable x 4) :
    phase m x = phase s.mem x := by
  apply congrArg (BitVec.setWidth 32)
  apply Mem.readN_congr _ _ _ 4
  exact fun i hi => h _ (e.free rd _ ⟨i,hi,rfl⟩)

end Libp2p.PeerScore.X86_64
