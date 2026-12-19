import Models.PeerDownX86_64Entry
import Proofs.PeerDownX86_64Segments
import Proofs.MeshRemoveX86_64Memory


namespace Libp2p.PeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable)
open MeshRemove.X86_64 (thenWrite widen unchanged)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false


theorem same (h : Stable c.owned s.mem m) : Same c s m :=
  h

theorem loaded (e : Boundary rights c s) (h : Stable c.owned s.mem m) :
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
  · exact .inr (Args.changing e.geometry w b hb)

theorem storeStable (e : Boundary rights c s) (h : Stable c.owned s.mem m)
    (w : c.writable x) (v : Word) : Stable c.owned s.mem (poke m x v) := by
  exact h.word (p:=x) (v:=v) (slotOwned e w)

theorem loadStore (e : Boundary rights c s) (w : c.writable x)
    (k : c.readable y) (v : Word) :
    peek (poke m x v) y = writeView (peek m) x v y := by
  unfold writeView
  split
  · subst y; exact PeerEvict.X86_64.readStored m x v
  · rename_i ne
    apply MeshRemove.X86_64.freshWord (m:=m) (x:=y) (y:=x) v
    rintro a ⟨j,hj⟩ ⟨l,hl⟩
    exact e.isolated x w y k (Ne.symm ne) a ⟨j.val,j.isLt,hj⟩ ⟨l.val,l.isLt,hl⟩

end Libp2p.PeerDown.X86_64
