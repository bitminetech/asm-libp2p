import Proofs.ShellLayoutX86_64Equal
import Proofs.ShellInitX86_64WindowsEnter
namespace Libp2p.ShellInit.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}
open ShellLayout (Params valid rounded stride pollOffset entriesOffset)

theorem leafImage (e : Boundary r b s) (h : Stable (owned s) s.mem m) :
    ShellLayout.X86_64.ImageLoaded (layoutBase b) m := by
  unfold ShellLayout.X86_64.ImageLoaded
  rw [← e.leafLoaded]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.leafFree _ hz) ⟨i,List.mem_range.mp hi,rfl⟩

theorem callOK (e : Boundary r b s) (sent : Sent b s u) :
    ShellLayout.X86_64.Entry (layoutBase b) u ∧ ShellLayout.X86_64.params u = params s := by
  obtain ⟨pc,live,stk,held,inPtr,outPtr,mem⟩ := sent
  have stable : Stable (owned s) s.mem u.mem := by
    rw [mem]
    exact localOnly (initOK s b)
  have retPC : u.mem.readSize .q u.regs.rsp = resume b := by
    rw [mem,stk,initial,readStored]
  constructor
  · refine ⟨leafImage e stable,live,pc,e.leafCodeExtent,e.leafFailureTarget,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [inPtr]; exact e.leafInputAligned
    · rw [outPtr]; exact e.leafOutputAligned
    · rw [stk]; exact e.leafStackAligned
    · rw [inPtr]; exact e.leafInputExtent
    · rw [outPtr]; exact e.leafOutputExtent
    · rw [stk]; exact e.leafStackExtent
    · rw [inPtr]; exact e.leafInputCanonical
    · rw [outPtr]; exact e.leafOutputCanonical
    · rw [stk]; exact e.leafStackCanonical
    · rw [inPtr,outPtr]; exact e.leafInputSeparate
    · rw [outPtr]; exact e.leafCodeSeparate
    · rw [stk,outPtr]; exact e.leafReturnSeparate
    · rw [retPC]; exact e.leafReturnCanonical
    · rw [retPC]; exact e.leafReturnOutside
  · have rd (j : Nat) (hj : j+8 ≤ 16) :
        u.mem.readSize .q (input s+word j) = s.mem.readSize .q (input s+word j) :=
      fixed stable (fun _ hit own => e.inputFree _ own (slice hj hit))
    have r0 := rd 0 (by decide)
    have r8 := rd 8 (by decide)
    simp [word] at r0 r8
    simp [params,ShellLayout.X86_64.params,Regs.get,inPtr,r0,r8]
    exact ⟨rfl,rfl⟩

theorem leafUnique {xs ys} (h : ShellLayout.X86_64.Retires b xs s t)
    (g : ShellLayout.X86_64.Retires b ys s u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | done => cases g <;> simp_all
  | next a _ ih =>
    cases g with
    | done => simp at len
    | next a' rest =>
      cases a with
      | exec i _ f =>
        cases a' with
        | exec j _ g =>
          have eq := Option.some.inj (f.symm.trans g)
          rw [← eq] at rest
          exact ih rest (Nat.succ.inj len)

theorem leafKept (e : ShellLayout.X86_64.Entry b s) (r : ShellLayout.X86_64.Run b s t) : Kept s t := by
  obtain ⟨u,h,_,_,_,regs⟩ := (ShellLayout.X86_64.equal.abi : ShellLayout.X86_64.ABIClaim) b s e
  obtain ⟨v,g,amb⟩ := (ShellLayout.X86_64.equal.effects : ShellLayout.X86_64.EffectsClaim) b s e
  have hu : u = t := leafUnique h r rfl
  have hv : v = t := leafUnique g r rfl
  subst u v
  obtain ⟨r1,r2,r3,r4,r5,r6,_,_⟩ := regs
  simp only [VarintLength.X86_64.ambient,Prod.mk.injEq] at amb
  exact ⟨r1,r2,r3,r4,r5,r6,amb.1,amb.2.1,by rw [amb.2.2.2.1]⟩

end Libp2p.ShellInit.X86_64.Windows
