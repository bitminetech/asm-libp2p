import Models.ShellInitARM64WindowsPlatform
import Proofs.ShellWsaStartARM64Equal
import Proofs.ShellInitARM64WindowsFill
namespace Libp2p.ShellInit.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}
open ShellLayout (Params valid rounded stride pollOffset entriesOffset)

theorem nativeImage {base : Word} {m n : Memory} (image : ShellWsaStart.ARM64.HasImage base m)
    (equal : ∀ j : Fin (4 * ShellWsaStart.ARM64.words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    ShellWsaStart.ARM64.HasImage base n := by
  intro i
  obtain ⟨alignment, execute, bytes⟩ := image i
  have cell (j : Fin 4) :
      n.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) =
      m.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using equal ⟨4 * i.val + j.val, by omega⟩
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change n.cells (_ + 0#64) = m.cells (_ + 0#64) at h0
  change n.cells (_ + 1#64) = m.cells (_ + 1#64) at h1
  change n.cells (_ + 2#64) = m.cells (_ + 2#64) at h2
  change n.cells (_ + 3#64) = m.cells (_ + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨alignment,
    by simpa [Memory.canExec, Memory.allPerm, Memory.perm, Memory.rawPerm, BitVec.add_assoc, h0, h1, h2, h3] using execute,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using bytes⟩





theorem internal {p : Word} (stk : u.sp = frame s)
    (hit : ShellWsaStart.ARM64.privateBytes u p) : native s p := by
  rcases hit with hit|hit
  · apply slice (k:=416) (n:=32) (by decide)
    simpa [ShellWsaStart.ARM64.frame,stk,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using hit
  · apply slice (k:=0) (n:=408) (by decide)
    simpa [ShellWsaStart.ARM64.frame,ShellWsaStart.ARM64.data,stk,word,
      BitVec.sub_eq_add_neg,BitVec.add_assoc] using hit

theorem within (room : Room (context s) (size s) (params s)) (call : StartupCall b s m u)
    {p : Word} (hit : ShellWsaStart.ARM64.owned u p) : owned s p := by
  rcases hit with tmp|flag
  · exact .inl (.inr (internal call.2.2.1 tmp))
  · have cap := room.space
    right
    rw [ShellWsaStart.ARM64.field,call.2.2.2.2.1] at flag
    exact slice (k:=72) (by omega) flag

theorem startOK (e : Boundary b s) (os : Platform b s)
    (room : Room (context s) (size s) (params s)) (call : StartupCall b s m u)
    (st : Stable (output s) (cached b s) m) (fresh : m.read64 (context s+72) = 0) :
    ShellWsaStart.ARM64.Boundary (startBase b) u ∧ Stable (owned s) s.mem u.mem := by
  have localMem := thenWrite (localOnly (cacheOK b s)) (expand st)
  have cap := room.space
  have bound := e.bounds.2.2
  have sub := @within b s u m room call
  obtain ⟨ip,live,stk,held,ctx,lr,mem⟩ := call
  have stable : Stable (owned s) s.mem u.mem := by
    rw [mem]
    exact localMem
  refine ⟨?_,stable⟩
  have im := nativeImage os.code (fun j => stable.2.2.2 _ fun hz => (os.separate _ hz).1 ⟨j,rfl⟩)
  have back := e.code ⟨41,by decide⟩
  refine ⟨im,ip,live,os.extent,?_,?_,?_,?_,?_,?_,os.apiAligned,os.apiExtent,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [stk]; exact e.leafStackAligned
  · rw [stk]; exact os.reserve
  · rw [lr,execStable stable]; exact back.2.1
  · rw [lr]; exact back.1
  · rw [lr]; exact os.outside
  · rw [execStable stable]; exact os.apiCode
  · rw [ctx]; omega
  · rw [ctx]; exact e.bounds.1
  · rw [ShellWsaStart.ARM64.field,ctx,mem,fresh]
  · rw [ShellWsaStart.ARM64.field,ctx,stable.2.2.1]; exact e.write 72 (by omega)
  · intro j hj
    rw [ShellWsaStart.ARM64.frame,stk,stable.2.2.1]
    exact ⟨stable.2.1 _ _ (os.scratch j hj).1,(os.scratch j hj).2⟩
  · rw [ShellWsaStart.ARM64.data,ShellWsaStart.ARM64.frame,stk,stable.2.2.1]
    exact os.data
  · intro p hit
    obtain ⟨code,api⟩ := os.separate p (sub hit)
    refine ⟨code,?_,api⟩
    rw [lr]
    exact fun h => (e.separate p (sub hit)).1 (slice (k:=164) (by decide) h)
  · intro p hit h
    rw [ctx] at h
    apply e.stackFree p (.inr (internal stk hit))
    apply slice (k:=0) (n:=80) (by omega)
    simpa [word] using h

end Libp2p.ShellInit.ARM64.Windows
