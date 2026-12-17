import Models.ShellCloseARM64WindowsPlatform
import Proofs.ShellWsaEndARM64Equal
import Proofs.ShellCloseARM64WindowsLeave
namespace Libp2p.ShellClose.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


theorem nativeImage {base : Word} {m n : Memory} (image : ShellWsaEnd.ARM64.HasImage base m)
    (equal : ∀ j : Fin (4 * ShellWsaEnd.ARM64.words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    ShellWsaEnd.ARM64.HasImage base n := by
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

def CleanupCall (b : Word) (s : State) (m : Memory) (u : State) :=
  u.pc = startBase b ∧ u.status = .Running ∧ u.sp = frame s ∧ Held s u ∧
  u.readReg64 .x0 = context s ∧
  u.readReg64 .lr = b+152 ∧ u.mem = m

theorem invoke {old : Memory} (e : Boundary b s) (g : Good s old m)
    (state : StateAt b s 148 m v) (ctx : v.readReg64 .x0 = context s) :
    ∃ u, Single b v (cleanupTrace b s) u ∧ CleanupCall b s m u := by
  obtain ⟨ip,live,stk,held,mem⟩ := state
  have im := loaded e g.stable
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ctx
  apply execute (xs:=cleanupPath)
  simp only [CleanupCall]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,noneSocket,
    cleanupPath,cleanupTrace,im,ip,live,stk,
    mem,ctx,startBase,BitVec.sub_eq_add_neg,tp,vec]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j lo hi
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert lo hi;decide
    simp [RegFile.write,g30,reg j lo hi]

theorem internal {p : Word} (stk : u.sp = frame s)
    (hit : ShellWsaEnd.ARM64.privateBytes u p) : native s p := by
  simpa only [native,ShellWsaEnd.ARM64.privateBytes,ShellWsaEnd.ARM64.frame,stk] using hit

theorem within (cap : 264 ≤ (size s).toNat) (call : CleanupCall b s m u)
    {p : Word} (hit : ShellWsaEnd.ARM64.owned u p) : owned s p := by
  rcases hit with tmp|flag
  · exact .inl (.inr (internal call.2.2.1 tmp))
  · right
    rw [ShellWsaEnd.ARM64.field,call.2.2.2.2.1] at flag
    exact slice (k:=72) (by omega) flag

theorem cleanupOK {old : Memory} (e : Boundary b s) (os : Platform b s)
    (call : CleanupCall b s m u) (g : Good s old m)
    (flag : m.read64 (context s+72) = started s) :
    ShellWsaEnd.ARM64.Boundary (startBase b) u ∧ Good s old u.mem ∧ ShellWsaEnd.ARM64.initial u = started s := by
  have cap := e.header
  have bound := e.bounds.2.2
  have sub := @within b s u m cap call
  obtain ⟨ip,live,stk,held,ctx,lr,mem⟩ := call
  have same : Good s old u.mem := by
    rw [mem]
    exact g
  have stable := same.stable
  have initial : ShellWsaEnd.ARM64.initial u = started s := by
    rw [ShellWsaEnd.ARM64.initial,ShellWsaEnd.ARM64.field,ctx,mem]
    exact flag
  refine ⟨?_,same,initial⟩
  have im := nativeImage os.code (fun j => stable.2.2.2 _ fun hz => (os.separate _ hz).1 ⟨j,rfl⟩)
  have back := e.code ⟨38,by decide⟩
  refine ⟨im,ip,live,os.extent,?_,?_,?_,?_,?_,?_,os.apiAligned,os.apiExtent,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [stk]; exact aligned e
  · rw [stk]; exact os.reserve
  · rw [lr,execStable stable]; exact back.2.1
  · rw [lr]; exact back.1
  · rw [lr]; exact os.outside
  · rw [execStable stable]; exact os.apiCode
  · rw [ctx]; omega
  · rw [ctx]; exact e.bounds.1
  · rw [initial];exact e.flag
  · rw [ShellWsaEnd.ARM64.field,ctx]; exact stable.2.1 _ _ (e.read 72 (by omega))
  · rw [ShellWsaEnd.ARM64.field,ctx,stable.2.2.1]; exact e.write 72 (by omega)
  · intro j hj
    rw [ShellWsaEnd.ARM64.frame,stk,stable.2.2.1]
    exact ⟨stable.2.1 _ _ (os.scratch j hj).1,(os.scratch j hj).2⟩
  · intro p hit
    obtain ⟨code,api⟩ := os.separate p (sub hit)
    refine ⟨code,?_,api⟩
    rw [lr]
    exact fun h => (e.separate p (sub hit)).1 (slice (k:=152) (by decide) h)
  · intro p hit h
    rw [ctx] at h
    apply e.stackFree p (.inr (internal stk hit))
    apply slice (k:=0) (n:=80) (by omega)
    simpa [word] using h

end Libp2p.ShellClose.ARM64.Windows
