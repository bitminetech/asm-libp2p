import Models.ShellInitX86_64WindowsPlatform
import Proofs.ShellWsaStartX86_64Equal
import Proofs.ShellInitX86_64WindowsFill
namespace Libp2p.ShellInit.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}
open ShellLayout (Params valid rounded stride pollOffset entriesOffset)

theorem nativeImage (e : Platform r b s) (h : Stable (owned s) s.mem m) :
    ShellWsaStart.X86_64.ImageLoaded (startBase b) m := by
  unfold ShellWsaStart.X86_64.ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩

theorem linkBody {p : Word} (h : Region (link s) 8 p) : body s p :=
  slice (k:=0) (n:=8) (by decide) (by simpa [word] using h)

theorem internal {p : Word} (stk : u.regs.rsp = link s)
    (hit : ShellWsaStart.X86_64.privateBytes u p) : native s p := by
  rcases hit with hit|hit|hit
  · apply slice (k:=0) (n:=8) (by decide)
    simpa [ShellWsaStart.X86_64.frame,ShellWsaStart.X86_64.link,stk,word,
      BitVec.sub_eq_add_neg,BitVec.add_assoc] using hit
  · apply slice (k:=8) (n:=32) (by decide)
    simpa [ShellWsaStart.X86_64.frame,stk,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using hit
  · apply slice (k:=40) (n:=408) (by decide)
    simpa [ShellWsaStart.X86_64.frame,ShellWsaStart.X86_64.data,stk,word,
      BitVec.sub_eq_add_neg,BitVec.add_assoc] using hit

theorem within (room : Room (context s) (size s) (params s)) (call : StartupCall b s m u)
    {p : Word} (hit : ShellWsaStart.X86_64.owned u p) : owned s p := by
  rcases hit with tmp|flag
  · exact .inl (.inr (internal call.2.2.1 tmp))
  · have cap := room.space
    right
    rw [ShellWsaStart.X86_64.field,call.2.2.2.2.1] at flag
    exact slice (k:=72) (by omega) flag

theorem startOK (e : Boundary r b s) (os : Platform r b s)
    (room : Room (context s) (size s) (params s)) (call : StartupCall b s m u)
    (st : Stable (output s) (cached b s) m) (fresh : m.readSize .q (context s+72) = 0) :
    ShellWsaStart.X86_64.Boundary r (startBase b) u ∧ Stable (owned s) s.mem u.mem := by
  have localMem := thenWrite (localOnly (cacheOK b s)) (expand st)
  have cap := room.space
  have bound := e.bounds.2.2
  have sub := @within b s u m room call
  obtain ⟨ip,live,stk,held,ctx,mem⟩ := call
  have stable : Stable (owned s) s.mem u.mem := by
    rw [mem]
    exact localMem.word (fun _ h => .inl (.inl (linkBody h)))
  refine ⟨?_,stable⟩
  have retPC : ShellWsaStart.X86_64.ret u = b+166 := by
    rw [ShellWsaStart.X86_64.ret,stk,mem,readStored]
  refine ⟨nativeImage os stable,ip,live,os.code,os.targets,os.extent,os.apiCode,os.apiTarget,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [stk]; exact e.leafStackAligned
  · rw [stk]; exact os.reserve
  · rw [stk]; exact Nat.le_of_lt e.leafStackExtent
  · rw [retPC]; exact e.targets 166 (by decide)
  · rw [retPC]; exact os.outside
  · rw [stk]; exact e.linkR
  · rw [ctx]; omega
  · rw [ctx]; exact e.bounds.1
  · rw [ShellWsaStart.X86_64.field,ctx,mem,unchanged]
    · exact fresh
    · exact fun p h hit => e.stackFree p (.inl (linkBody hit)) (slice (k:=72) (by omega) h)
  · rw [ShellWsaStart.X86_64.field,ctx]; exact e.write 72 (by omega)
  · rw [ShellWsaStart.X86_64.link,ShellWsaStart.X86_64.data,ShellWsaStart.X86_64.frame,stk]
    exact os.scratch
  · intro p hit
    obtain ⟨code,api⟩ := os.separate p (sub hit)
    refine ⟨code,?_,api⟩
    rw [stk]
    intro l
    rcases hit with hit|hit
    · exact os.independent p (internal stk hit) (linkBody l)
    · rw [ShellWsaStart.X86_64.field,ctx] at hit
      exact e.stackFree p (.inl (linkBody l)) (slice (k:=72) (by omega) hit)
  · intro p hit h
    rw [ctx] at h
    apply e.stackFree p (.inr (internal stk hit))
    apply slice (k:=0) (n:=80) (by omega)
    simpa [word] using h

end Libp2p.ShellInit.X86_64.Windows
