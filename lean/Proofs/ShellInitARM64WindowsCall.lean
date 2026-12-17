import Proofs.ShellLayoutARM64Equal
import Proofs.ShellInitARM64WindowsEnter
namespace Libp2p.ShellInit.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}
open ShellLayout (Params valid rounded stride pollOffset entriesOffset)

theorem leafImage {base : Word} {m n : Memory} (image : ShellLayout.ARM64.HasImage base m)
    (equal : ∀ j : Fin (4 * ShellLayout.ARM64.words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    ShellLayout.ARM64.HasImage base n := by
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




theorem execStable {P : Word → Prop} (h : Stable P m n) (p : Word) (len : Nat) :
    n.canExec p len = m.canExec p len := by
  unfold Memory.canExec
  induction len generalizing p with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm.eq_2,h.1,ih]

theorem callOK (e : Boundary b s) (sent : Sent b s u) :
    ShellLayout.ARM64.Entry (layoutBase b) u ∧ ShellLayout.ARM64.params u = params s := by
  obtain ⟨pc,live,stk,held,inPtr,outPtr,lr,mem⟩ := sent
  have stable : Stable (owned s) s.mem u.mem := by
    rw [mem]
    exact localOnly (initOK s)
  have im := leafImage e.leafLoaded (fun j => stable.2.2.2 _ fun hz => e.leafFree _ hz ⟨j,rfl⟩)
  constructor
  · refine ⟨im,live,pc,e.leafCodeExtent,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [inPtr]; exact stable.2.1 _ _ e.leafCapacityReadable
    · rw [inPtr]; exact stable.2.1 _ _ e.leafBufferReadable
    · intro k; rw [outPtr,stable.2.2.1]; exact e.leafOutputWritable k
    · rw [inPtr]; exact e.leafInputAligned
    · rw [outPtr]; exact e.leafOutputAligned
    · rw [inPtr]; exact e.leafInputExtent
    · rw [outPtr]; exact e.leafOutputExtent
    · rw [inPtr,outPtr]; exact e.leafInputSeparate
    · rw [outPtr]; exact e.leafCodeSeparate
    · rw [stk]; exact e.leafStackAligned
    · rw [lr]; exact e.leafReturnAligned
    · rw [lr,execStable stable]; exact e.leafReturnExecutable
    · rw [lr]; exact e.leafReturnOutside
  · have rd (j : Nat) (hj : j+8 ≤ 16) :
        u.mem.read64 (input s+word j) = s.mem.read64 (input s+word j) :=
      fixed stable (fun _ hit own => e.inputFree _ own (slice hj hit))
    have r0 := rd 0 (by decide)
    have r8 := rd 8 (by decide)
    simp [word] at r0 r8
    simp [params,ShellLayout.ARM64.params,inPtr,r0,r8]
    exact ⟨rfl,rfl⟩

theorem leafUnique {xs ys} (h : ShellLayout.ARM64.Retires (ShellLayout.ARM64.program b) xs s t)
    (g : ShellLayout.ARM64.Retires (ShellLayout.ARM64.program b) ys s u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | done => cases g <;> simp_all
  | next a _ ih =>
    cases g with
    | done => simp at len
    | next a' rest =>
      cases a with
      | exec _ f _ _ =>
        cases a' with
        | exec _ g _ _ =>
          have eq := Option.some.inj (f.symm.trans g)
          rw [← eq] at rest
          exact ih rest (Nat.succ.inj len)

theorem leafKept (e : ShellLayout.ARM64.Entry b s) (r : ShellLayout.ARM64.Run b s t) : Held s t := by
  obtain ⟨u,h,_,_,_,regs⟩ := (ShellLayout.ARM64.equal.abi : ShellLayout.ARM64.ABIClaim) b s e
  obtain ⟨v,g,_,amb⟩ := (ShellLayout.ARM64.equal.effects : ShellLayout.ARM64.EffectsClaim) b s e
  have hu : u = t := leafUnique h r rfl
  have hv : v = t := leafUnique g r rfl
  subst u v
  have tp := congrArg State.tpidrEl0 amb
  refine ⟨?_,?_,tp⟩
  · intro j lo hi
    apply regs
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro inside
    rcases inside with h|h|h|h|h|h|h|h <;> subst j <;> revert lo <;> decide
  · have hv := congrArg State.vregs amb
    have vec : t.vregs = s.vregs := hv
    simp [State.readVReg128,vec]

end Libp2p.ShellInit.ARM64.Windows
